theory QKD_KME
  imports QKD_Network_IOA
begin

fun keyStore_add:: "('keyID, 'keyVal, 'proc) key_store ⇒ 'keyID ⇒ 'keyVal option ⇒ 'proc ⇒ ('keyID, 'keyVal, 'proc) key_store" where
  ‹keyStore_add store keyID keyVal kmePartner = 
    (case store keyID of
      Some (oldVal, oldPartner, conf, res) ⇒ store(keyID ↦ (keyVal, kmePartner, conf, res))
    | None ⇒ store(keyID ↦ (keyVal, kmePartner, False, None)))›

fun keyStore_confirm:: "('keyID, 'keyVal, 'proc) key_store ⇒ 'keyID ⇒ 'proc ⇒ ('keyID, 'keyVal, 'proc) key_store" where
  ‹keyStore_confirm store keyID kmePartner = 
    (case store keyID of
      Some (oldVal, oldPartner, conf, res) ⇒ store(keyID ↦ (oldVal, oldPartner, True, res))
    | None ⇒ store(keyID ↦ (None, kmePartner, True, None)))›

fun keyStore_reserve:: "('keyID, 'keyVal, 'proc) key_store ⇒ 'keyID ⇒ 'proc ⇒ ('keyID, 'keyVal, 'proc) key_store" where
  ‹keyStore_reserve store keyID procID = 
    (case store keyID of
      Some (oldVal, oldPartner, conf, res) ⇒ store(keyID ↦ (oldVal, oldPartner, conf, Some procID))
    | None ⇒ store(keyID ↦ (None, procID, False, Some procID)))›

fun keyStore_remove:: "('keyID, 'keyVal, 'proc) key_store ⇒ 'keyID ⇒ ('keyID, 'keyVal, 'proc) key_store" where
  ‹keyStore_remove store keyID = store(keyID := None)›

type_synonym 'keyVal cipher_function = "'keyVal ⇒ 'keyVal ⇒ 'keyVal"

inductive kme_step :: "'keyVal cipher_function ⇒ 'keyVal cipher_function ⇒ ('keyID, 'keyVal, 'proc) kme_state ⇒ ('proc, ('keyID, 'keyVal, 'proc) msg) action ⇒ ('keyID, 'keyVal, 'proc) kme_state ⇒ ('proc × ('keyID, 'keyVal, 'proc) msg) set ⇒ bool" where
  KMPost_NewKeyVal:
  ‹sender ∈ bridgeIDs ⟹
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (KMPost otherKme keyID keyVal))
            (Kme (keyStore_add store keyID (Some keyVal) otherKme) route saeToKme bridgeIDs kmeIDs)
            {(sender, OK), (otherKme, KMPut rcpt keyID None)}› |
  KMPut_Confirm:
  ‹sender ∈ kmeIDs ⟹
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (KMPut otherKme keyID None))
            (Kme (keyStore_confirm store keyID otherKme) route saeToKme bridgeIDs kmeIDs)
            {}› |
  GetKey:
  ‹store keyID = Some (Some val, route slaveSae, True, None) ⟹ 
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (GetKey host slaveSae))
            (KmeWaitReserve keyID sender store route saeToKme bridgeIDs kmeIDs)
            {(route slaveSae, KMPut rcpt keyID (Some slaveSae))}› |
  KMPut_Reserve:
  ‹sender ∈ kmeIDs ⟹
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (KMPut otherKme keyID (Some slaveSae)))
            (Kme (keyStore_reserve store keyID slaveSae) route saeToKme bridgeIDs kmeIDs)
            {(otherKme, OK)}› |
  GetKey_Reserved:
  ‹store keyID = Some (Some val, sender, conf, res) ⟹
   kme_step enc dec
            (KmeWaitReserve keyID saeID store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt OK)
            (Kme (keyStore_remove store keyID) route saeToKme bridgeIDs kmeIDs)
            {(saeID, KeyResponse keyID val)}› |
  GetKeyWithID_IDFound:
  ‹store keyID = Some (Some val, saeToKme masterSae, True, Some sender) ⟹
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (GetKeyWithID host masterSae keyID))
            (Kme (keyStore_remove store keyID) route saeToKme bridgeIDs kmeIDs)
            {(sender, KeyResponse keyID val)}› |
  GetKeyWithID_IDNotFound:
  ‹store keyID = None ⟹
   route masterSae = nextKme ⟹
   store keyID2 = Some (Some val2, nextKme, True, None) ⟹
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (GetKeyWithID host masterSae keyID))
            (KmeWaitHop masterSae sender nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            {(nextKme, KMPut rcpt keyID2 (Some rcpt))}› |
  GetKeyWithID_IDNotFound_Reserved:
  ‹kme_step enc dec
            (KmeWaitHop masterSae slaveSae nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            (Receive nextKme rcpt OK)
            (KmeWaitHop masterSae slaveSae nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            {(nextKme, KMGet masterSae keyID keyID2 slaveSae)}› |
  KMGetKeyWithID_IDFound:
  ‹store keyID = Some (Some val, saeToKme masterSae, True, Some slaveSae) ⟹
   store keyID2 = Some (Some val2, sender, True, Some sender) ⟹
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (KMGet masterSae keyID keyID2 slaveSae))
            (Kme (keyStore_remove (keyStore_remove store keyID) keyID2) route saeToKme bridgeIDs kmeIDs)
            {(sender, KMKeyResponse keyID2 keyID (enc val val2))}› |
  KMGetKeyWithID_IDNotFound:
  ‹store keyID = None ⟹
   store keyID2 = Some (Some val2, sender, True, Some sender) ⟹
   route masterSae = nextKme ⟹
   store keyID3 = Some (Some val3, nextKme, True, None) ⟹
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (KMGet masterSae keyID keyID2 slaveSae))
            (KmeWaitHopRec keyID3 masterSae slaveSae sender nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            {(nextKme, KMPut rcpt keyID3 (Some rcpt))}› |
  KMGetKeyWithID_IDNotFound_Reserved:
  ‹kme_step enc dec
            (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            (Receive nextKme rcpt OK)
            (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            {(nextKme, KMGet masterSae keyID keyID3 slaveSae)}› |
  KMGetKeyWithID_IDNotFound_Return:
  ‹store keyID2 = Some (Some val2, prevKme, True, Some prevKme) ⟹
   store keyID3 = Some (Some val3, nextKme, True, None) ⟹
   kme_step enc dec
            (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            (Receive nextKme rcpt (KMKeyResponse keyID3 keyID keyVal'))
            (Kme (keyStore_remove (keyStore_remove store keyID2) keyID3) route saeToKme bridgeIDs kmeIDs)
            {(prevKme, KMKeyResponse keyID2 keyID (enc (dec keyVal' val3) val2))}› |
  GetKeyWithID_IDNotFound_Return:
  ‹store keyID2 = Some (Some val2, nextKme, True, None) ⟹
   kme_step enc dec
            (KmeWaitHop masterSae slaveSae nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            (Receive nextKme rcpt (KMKeyResponse keyID2 keyID keyVal'))
            (Kme (keyStore_remove store keyID2) route saeToKme bridgeIDs kmeIDs)
            {(slaveSae, KeyResponse keyID (dec keyVal' val2))}›

locale Kme_locale =
  fixes kmeID :: 'proc
    and route :: "'proc ⇒ 'proc"
    and saeToKme :: "'proc ⇒ 'proc"
    and bridgeIDs :: "'proc set"
    and appIDs :: "'proc set"
    and enc :: "'keyVal ⇒ 'keyVal ⇒ 'keyVal"
    and dec :: "'keyVal ⇒ 'keyVal ⇒ 'keyVal"
  assumes cipher_correctness: "dec (enc val v1) v2 = val ⟷ v1 = v2"
begin

sublocale Network_IOA
  kmeID
  "{}"
  "Kme (λkeyID. None) route saeToKme bridgeIDs appIDs"
  "kme_step enc dec"
proof
  show "∀rcpt msg. Send kmeID rcpt msg ∉ {}"
    by auto
qed

end

end