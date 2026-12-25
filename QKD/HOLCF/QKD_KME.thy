theory QKD_KME
  imports QKD_Network_IOA
begin

fun keyStore_add:: "('keyID, 'keyVal, 'proc) key_store \<Rightarrow> 'keyID \<Rightarrow> 'keyVal option \<Rightarrow> 'proc \<Rightarrow> ('keyID, 'keyVal, 'proc) key_store" where
  \<open>keyStore_add store keyID keyVal kmePartner = 
    (case store keyID of
      Some (oldVal, oldPartner, conf, res) \<Rightarrow> store(keyID \<mapsto> (keyVal, kmePartner, conf, res))
    | None \<Rightarrow> store(keyID \<mapsto> (keyVal, kmePartner, False, None)))\<close>

fun keyStore_confirm:: "('keyID, 'keyVal, 'proc) key_store \<Rightarrow> 'keyID \<Rightarrow> 'proc \<Rightarrow> ('keyID, 'keyVal, 'proc) key_store" where
  \<open>keyStore_confirm store keyID kmePartner = 
    (case store keyID of
      Some (oldVal, oldPartner, conf, res) \<Rightarrow> store(keyID \<mapsto> (oldVal, oldPartner, True, res))
    | None \<Rightarrow> store(keyID \<mapsto> (None, kmePartner, True, None)))\<close>

fun keyStore_reserve:: "('keyID, 'keyVal, 'proc) key_store \<Rightarrow> 'keyID \<Rightarrow> 'proc \<Rightarrow> ('keyID, 'keyVal, 'proc) key_store" where
  \<open>keyStore_reserve store keyID procID = 
    (case store keyID of
      Some (oldVal, oldPartner, conf, res) \<Rightarrow> store(keyID \<mapsto> (oldVal, oldPartner, conf, Some procID))
    | None \<Rightarrow> store(keyID \<mapsto> (None, procID, False, Some procID)))\<close>

fun keyStore_remove:: "('keyID, 'keyVal, 'proc) key_store \<Rightarrow> 'keyID \<Rightarrow> ('keyID, 'keyVal, 'proc) key_store" where
  \<open>keyStore_remove store keyID = store(keyID := None)\<close>

type_synonym 'keyVal cipher_function = "'keyVal \<Rightarrow> 'keyVal \<Rightarrow> 'keyVal"

inductive kme_step :: "'keyVal cipher_function \<Rightarrow> 'keyVal cipher_function \<Rightarrow> ('keyID, 'keyVal, 'proc) kme_state \<Rightarrow> ('proc, ('keyID, 'keyVal, 'proc) msg) action \<Rightarrow> ('keyID, 'keyVal, 'proc) kme_state \<Rightarrow> ('proc \<times> ('keyID, 'keyVal, 'proc) msg) set \<Rightarrow> bool" where
  KMPost_NewKeyVal:
  \<open>sender \<in> bridgeIDs \<Longrightarrow>
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (KMPost otherKme keyID keyVal))
            (Kme (keyStore_add store keyID (Some keyVal) otherKme) route saeToKme bridgeIDs kmeIDs)
            {(sender, OK), (otherKme, KMPut rcpt keyID None)}\<close> |
  KMPut_Confirm:
  \<open>sender \<in> kmeIDs \<Longrightarrow>
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (KMPut otherKme keyID None))
            (Kme (keyStore_confirm store keyID otherKme) route saeToKme bridgeIDs kmeIDs)
            {(sender, OK)}\<close> |
  GetKey:
  \<open>store keyID = Some (Some val, route slaveSae, True, None) \<Longrightarrow> 
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (GetKey host slaveSae))
            (KmeWaitReserve keyID sender store route saeToKme bridgeIDs kmeIDs)
            {(route slaveSae, KMPut rcpt keyID (Some slaveSae))}\<close> |
  KMPut_Reserve:
  \<open>sender \<in> kmeIDs \<Longrightarrow>
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (KMPut otherKme keyID (Some slaveSae)))
            (Kme (keyStore_reserve store keyID slaveSae) route saeToKme bridgeIDs kmeIDs)
            {(otherKme, OK)}\<close> |
  GetKey_Reserved:
  \<open>store keyID = Some (Some val, sender, conf, res) \<Longrightarrow>
   kme_step enc dec
            (KmeWaitReserve keyID saeID store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt OK)
            (Kme (keyStore_remove store keyID) route saeToKme bridgeIDs kmeIDs)
            {(saeID, KeyResponse keyID val)}\<close> |
  GetKeyWithID_IDFound:
  \<open>store keyID = Some (Some val, saeToKme masterSae, True, Some sender) \<Longrightarrow>
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (GetKeyWithID host masterSae keyID))
            (Kme (keyStore_remove store keyID) route saeToKme bridgeIDs kmeIDs)
            {(sender, KeyResponse keyID val)}\<close> |
  GetKeyWithID_IDNotFound:
  \<open>store keyID = None \<Longrightarrow>
   route masterSae = nextKme \<Longrightarrow>
   store keyID2 = Some (Some val2, nextKme, True, None) \<Longrightarrow>
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (GetKeyWithID host masterSae keyID))
            (KmeWaitHop masterSae sender nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            {(nextKme, KMPut rcpt keyID2 (Some rcpt))}\<close> |
  GetKeyWithID_IDNotFound_Reserved:
  \<open>kme_step enc dec
            (KmeWaitHop masterSae slaveSae nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            (Receive nextKme rcpt OK)
            (KmeWaitHop masterSae slaveSae nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            {(nextKme, KMGet masterSae keyID keyID2 slaveSae)}\<close> |
  KMGetKeyWithID_IDFound:
  \<open>store keyID = Some (Some val, saeToKme masterSae, True, Some slaveSae) \<Longrightarrow>
   store keyID2 = Some (Some val2, sender, True, Some sender) \<Longrightarrow>
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (KMGet masterSae keyID keyID2 slaveSae))
            (Kme (keyStore_remove (keyStore_remove store keyID) keyID2) route saeToKme bridgeIDs kmeIDs)
            {(sender, KMKeyResponse keyID2 keyID (enc val val2))}\<close> |
  KMGetKeyWithID_IDNotFound:
  \<open>store keyID = None \<Longrightarrow>
   store keyID2 = Some (Some val2, sender, True, Some sender) \<Longrightarrow>
   route masterSae = nextKme \<Longrightarrow>
   store keyID3 = Some (Some val3, nextKme, True, None) \<Longrightarrow>
   kme_step enc dec
            (Kme store route saeToKme bridgeIDs kmeIDs)
            (Receive sender rcpt (KMGet masterSae keyID keyID2 slaveSae))
            (KmeWaitHopRec keyID3 masterSae slaveSae sender nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            {(nextKme, KMPut rcpt keyID3 (Some rcpt))}\<close> |
  KMGetKeyWithID_IDNotFound_Reserved:
  \<open>kme_step enc dec
            (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            (Receive nextKme rcpt OK)
            (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            {(nextKme, KMGet masterSae keyID keyID3 slaveSae)}\<close> |
  KMGetKeyWithID_IDNotFound_Return:
  \<open>store keyID2 = Some (Some val2, prevKme, True, Some prevKme) \<Longrightarrow>
   store keyID3 = Some (Some val3, nextKme, True, None) \<Longrightarrow>
   kme_step enc dec
            (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            (Receive nextKme rcpt (KMKeyResponse keyID3 keyID keyVal'))
            (Kme (keyStore_remove (keyStore_remove store keyID2) keyID3) route saeToKme bridgeIDs kmeIDs)
            {(prevKme, KMKeyResponse keyID2 keyID (enc (dec keyVal' val3) val2))}\<close> |
  GetKeyWithID_IDNotFound_Return:
  \<open>store keyID2 = Some (Some val2, nextKme, True, None) \<Longrightarrow>
   kme_step enc dec
            (KmeWaitHop masterSae slaveSae nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
            (Receive nextKme rcpt (KMKeyResponse keyID2 keyID keyVal'))
            (Kme (keyStore_remove store keyID2) route saeToKme bridgeIDs kmeIDs)
            {(slaveSae, KeyResponse keyID (dec keyVal' val2))}\<close>

locale Kme_locale =
  fixes kmeID :: 'proc
    and route :: "'proc \<Rightarrow> 'proc"
    and saeToKme :: "'proc \<Rightarrow> 'proc"
    and bridgeIDs :: "'proc set"
    and appIDs :: "'proc set"
    and enc :: "'keyVal \<Rightarrow> 'keyVal \<Rightarrow> 'keyVal"
    and dec :: "'keyVal \<Rightarrow> 'keyVal \<Rightarrow> 'keyVal"
  assumes cipher_correctness: "dec (enc val v1) v2 = val \<longleftrightarrow> v1 = v2"
begin

sublocale Network_IOA
  kmeID
  "{}"
  "Kme (\<lambda>keyID. None) route saeToKme bridgeIDs appIDs"
  "kme_step enc dec"
proof
  show "\<forall>rcpt msg. Send kmeID rcpt msg \<notin> {}"
    by auto
qed

end

end