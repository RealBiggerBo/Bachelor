theory QKD_inv_def
  imports QKD_Datatypes
begin

abbreviation app where
  ‹app s n ≡ (fst s) n›

abbreviation kme where
  ‹kme s n ≡ (fst (snd s)) n›

abbreviation bridge where
  ‹bridge s n bridgeID ≡ (fst (snd (snd s))) (n, bridgeID)›

abbreviation qkd_layer where
  ‹qkd_layer s ≡ fst (snd (snd (snd s)))›

abbreviation network where
  ‹network s ≡ (snd (snd (snd (snd s))))›

fun kme_has_key where
  ‹kme_has_key (IoaState (Kme store _ _ _ _) _) keyID keyVal = (∃a b c. store(keyID) = Some (Some keyVal, a, b, c))› |
  ‹kme_has_key (IoaState (KmeWaitReserve _ _ store _ _ _ _) _) keyID keyVal = (∃a b c. store(keyID) = Some (Some keyVal, a, b, c))› |
  ‹kme_has_key (IoaState (KmeWaitHop _ _ _ _ _ store _ _ _ _) _) keyID keyVal = (∃a b c. store(keyID) = Some (Some keyVal, a, b, c))› |
  ‹kme_has_key (IoaState (KmeWaitHopRec _ _ _ _ _ _ _ store _ _ _ _) _) keyID keyVal = (∃a b c. store(keyID) = Some (Some keyVal, a, b, c))›

fun kme_get_store where
  ‹kme_get_store (IoaState (Kme store _ _ _ _) _) = store› |
  ‹kme_get_store (IoaState (KmeWaitReserve _ _ store _ _ _ _) _) = store› |
  ‹kme_get_store (IoaState (KmeWaitHop _ _ _ _ _ store _ _ _ _) _) = store› |
  ‹kme_get_store (IoaState (KmeWaitHopRec _ _ _ _ _ _ _ store _ _ _ _) _) = store›

fun kme_get_bridgeIDs_field where
  ‹kme_get_bridgeIDs_field (IoaState (Kme _ _ _ bridgeIDs _) _) = bridgeIDs› |
  ‹kme_get_bridgeIDs_field (IoaState (KmeWaitReserve _ _ _ _ _ bridgeIDs _) _) = bridgeIDs› |
  ‹kme_get_bridgeIDs_field (IoaState (KmeWaitHop _ _ _ _ _ _ _ _ bridgeIDs _) _) = bridgeIDs› |
  ‹kme_get_bridgeIDs_field (IoaState (KmeWaitHopRec _ _ _ _ _ _ _ _ _ _ bridgeIDs _) _) = bridgeIDs›

fun kme_get_kmeIDs_field where
  ‹kme_get_kmeIDs_field (IoaState (Kme _ _ _ _ kmeIDs) _) = kmeIDs› |
  ‹kme_get_kmeIDs_field (IoaState (KmeWaitReserve _ _ _ _ _ _ kmeIDs) _) = kmeIDs› |
  ‹kme_get_kmeIDs_field (IoaState (KmeWaitHop _ _ _ _ _ _ _ _ _ kmeIDs) _) = kmeIDs› |
  ‹kme_get_kmeIDs_field (IoaState (KmeWaitHopRec _ _ _ _ _ _ _ _ _ _ _ kmeIDs) _) = kmeIDs›

fun kme_has_decryptionKeyID where
  ‹kme_has_decryptionKeyID (IoaState (KmeWaitHop _ _ _ _ keyID2 _ _ _ _ _) _) = Some keyID2› |
  ‹kme_has_decryptionKeyID (IoaState (KmeWaitHopRec keyID3 _ _ _ _ _ _ _ _ _ _ _) _) = Some keyID3› |
  ‹kme_has_decryptionKeyID _ = None›

abbreviation qkd_has_key where
  ‹qkd_has_key s keyID keyVal ≡ ∃gen sent. (qkd_layer s = QKD gen sent) ∧ (keyID, keyVal) ∈ (snd ` gen ∪ sent)›

abbreviation network_has_msg where
  ‹network_has_msg s sender rcpt msg ≡ msg ∈ (set ((network s) (sender, rcpt)))›

definition key_consistent where
  ‹key_consistent nodes s ⟷
    (∀n1 n2 msgs1 msgs2 master1 master2 oSae1 oSae2 kme1 kme2 store1 store2 keyID keyVal1 keyVal2.
      n1 ∈ nodes ∧ 
      n2 ∈ nodes ∧ 
      app s n1 = IoaState (App master1 oSae1 kme1 store1) msgs1 ∧
      app s n2 = IoaState (App master2 oSae2 kme2 store2) msgs2 ∧
      (keyID, keyVal1) ∈ store1 ∧
      (keyID, keyVal2) ∈ store2
      ⟶ keyVal1 = keyVal2)›

(*Proofed till here*)
definition app_key_sent where
  ‹app_key_sent nodes s ⟷
    (∀n master oSae kme store msgs keyID keyVal.
      n ∈ nodes ∧
      app s n = IoaState (App master oSae kme store) msgs ∧
      (keyID, keyVal) ∈ store
      ⟶ qkd_has_key s keyID keyVal)›

definition app_kme_field_valid where
  ‹app_kme_field_valid nodes kmeID s ⟷
    (∀n master oSae kme store msgs.
      n ∈ nodes ∧
      app s n = IoaState (App master oSae kme store) msgs
      ⟶ kme ∈ kmeID ` nodes)›

definition kme_app_msg_sent where
  ‹kme_app_msg_sent nodes appID kmeID s ⟷
    (∀s1 r1 keyID keyVal.
      s1 ∈ kmeID ` nodes ∧
      r1 ∈ appID ` nodes ∧
      network_has_msg s s1 r1 (KeyResponse keyID keyVal)
      ⟶ qkd_has_key s keyID keyVal)›

definition kme_app_buffer_sent where
  ‹kme_app_buffer_sent nodes appID kmeID s ⟷
    (∀n1 n2 state msgs keyID keyVal.
      n1 ∈ nodes ∧
      n2 ∈ nodes ∧
      kme s n1 = IoaState state msgs ∧
      (kmeID n1, appID n2, KeyResponse keyID keyVal) ∈ msgs
      ⟶ qkd_has_key s keyID keyVal)›

definition kme_kme_msg_sent where
  ‹kme_kme_msg_sent nodes kmeID dec s ⟷
    (∀s1 r1 encKeyID keyID keyVal' encKeyVal.
      s1 ∈ kmeID ` nodes ∧
      r1 ∈ kmeID ` nodes ∧
      network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal') ∧
      qkd_has_key s encKeyID encKeyVal
      ⟶ qkd_has_key s keyID (dec keyVal' encKeyVal))›

definition kme_kme_buffer_sent where
  ‹kme_kme_buffer_sent nodes kmeID dec s ⟷
    (∀n1 n2 state msgs encKeyID keyID keyVal' encKeyVal.
      n1 ∈ nodes ∧
      n2 ∈ nodes ∧
      kme s n1 = IoaState state msgs ∧
      (kmeID n1, kmeID n2, KMKeyResponse encKeyID keyID keyVal') ∈ msgs ∧
      qkd_has_key s encKeyID encKeyVal
      ⟶ qkd_has_key s keyID (dec keyVal' encKeyVal))›

abbreviation kme_kme_sent where
  ‹kme_kme_sent nodes kmeID dec s ≡
    kme_kme_msg_sent nodes kmeID dec s ∧ kme_kme_buffer_sent nodes kmeID dec s›

definition kme_msg_KMKeyResponse_field_valid where
  ‹kme_msg_KMKeyResponse_field_valid nodes kmeID s ⟷
    (∀s1 r1 encKeyID keyID keyVal'.
      s1 ∈ kmeID ` nodes ∧
      r1 ∈ kmeID ` nodes ∧
      network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')
      ⟶ (∃encKeyVal. qkd_has_key s encKeyID  encKeyVal))›

definition kme_buffer_msg_KMKeyResponse_field_valid where
  ‹kme_buffer_msg_KMKeyResponse_field_valid nodes kmeID s ⟷
    (∀n rcpt state msgs encKeyID keyID keyVal'.
      n ∈ nodes ∧
      kme s n = IoaState state msgs ∧
      (kmeID n, rcpt, KMKeyResponse encKeyID keyID keyVal') ∈ msgs
      ⟶ (∃encKeyVal. qkd_has_key s encKeyID  encKeyVal))›

definition kme_store_partnerField_valid where
  ‹kme_store_partnerField_valid nodes kmeID s ⟷
    (∀n keyID keyVal partner conf res.
      n ∈ nodes ∧
      kme_get_store (kme s n) keyID = Some (Some keyVal, partner, conf, res)
      ⟶ partner ∈ kmeID ` nodes)›

definition kme_kmeIDs_field_valid where
  ‹kme_kmeIDs_field_valid nodes kmeID s ⟷
    (∀n kmeIDs.
      n ∈ nodes ∧
      kmeIDs = kme_get_kmeIDs_field (kme s n)
      ⟶ kmeIDs = kmeID ` nodes)›

definition kme_msg_field_valid where
  ‹kme_msg_field_valid nodes kmeID s ⟷
    (∀sender rcpt kme keyID res. 
      sender ∈ kmeID ` nodes ∧
      network_has_msg s sender rcpt (KMPut kme keyID res)
      ⟶ kme ∈ kmeID ` nodes)›

definition kme_buffer_msg_field_valid where
  ‹kme_buffer_msg_field_valid nodes kmeID s ⟷
    (∀n state msgs rcpt kme' keyID res.
      n ∈ nodes ∧
      kme s n = IoaState state msgs ∧
      (kmeID n, rcpt, KMPut kme' keyID res) ∈ msgs
      ⟶ kme' ∈ kmeID ` nodes)›

definition bridge_kme_msgField_valid where
  ‹bridge_kme_msgField_valid nodes bridgeIDs kmeID s ⟷
    (∀sender rcpt otherKme keyID keyVal. 
      sender ∈ ⋃(bridgeIDs ` nodes) ∧
      network_has_msg s sender rcpt (KMPost otherKme keyID keyVal)
      ⟶ otherKme ∈ kmeID ` nodes)›

definition bridge_buffer_msg_field_valid where
  ‹bridge_buffer_msg_field_valid nodes bridgeIDs kmeID s ⟷
    (∀n b state msgs rcpt otherKme keyID keyVal.
      n ∈ nodes ∧
      b ∈ bridgeIDs n ∧
      bridge s n b = IoaState state msgs ∧
      (b, rcpt, KMPost otherKme keyID keyVal) ∈ msgs
      ⟶ otherKme ∈ kmeID ` nodes)›

definition bridge_otherKme_field_valid where
  ‹bridge_otherKme_field_valid nodes bridgeIDs kmeID s ⟷
    (∀n b isMaster otherBridge otherKme qkd kme msgs.
      n ∈ nodes ∧
      b ∈ bridgeIDs n ∧
      bridge s n b = IoaState (Bridge isMaster otherBridge otherKme qkd kme) msgs
      ⟶ otherKme ∈ kmeID ` nodes)›

definition kme_store_key_sent where
  ‹kme_store_key_sent nodes kmeID s ⟷
    (∀n keyID keyVal.
      n ∈ nodes ∧
      kme_has_key (kme s n) keyID keyVal
      ⟶ qkd_has_key s keyID keyVal)›

definition kme_bridgeIDs_field_valid where
  ‹kme_bridgeIDs_field_valid nodes bridgeIDs s ⟷
    (∀n bridgeIDs'.
      n ∈ nodes ∧
      bridgeIDs' = kme_get_bridgeIDs_field (kme s n)
      ⟶ bridgeIDs' = bridgeIDs n)›

definition bridge_kme_msg_sent where
  ‹bridge_kme_msg_sent nodes kmeID bridgeIDs s ⟷
    (∀s1 r1 otherKme keyID keyVal.
      s1 ∈ ⋃(bridgeIDs ` nodes) ∧
      r1 ∈ kmeID ` nodes ∧
      network_has_msg s s1 r1 (KMPost otherKme keyID keyVal)
      ⟶ qkd_has_key s keyID keyVal)›

definition bridge_kme_buffer_sent where
  ‹bridge_kme_buffer_sent nodes bridgeIDs s ⟷
    (∀n b state msgs otherKme rcpt keyID keyVal.
      n ∈ nodes ∧
      b ∈ bridgeIDs n ∧
      bridge s n b = IoaState state msgs ∧
      (b, rcpt, KMPost otherKme keyID keyVal) ∈ msgs
      ⟶ qkd_has_key s keyID keyVal)›

definition bridge_qkd_field_valid where
  ‹bridge_qkd_field_valid nodes bridgeIDs qkdID s ⟷
    (∀n b isMaster masterBridge otherKme qkd kme msgs.
      n ∈ nodes ∧
      b ∈ bridgeIDs n ∧
      bridge s n b = IoaState (Bridge isMaster masterBridge otherKme qkd kme) msgs
      ⟶ qkd ∈ qkdID ` ⋃ (bridgeIDs ` nodes))›

definition qkd_bridge_msg_sent where
  ‹qkd_bridge_msg_sent nodes bridgeIDs qkdID s ⟷
    (∀s1 r1 keyID keyVal.
      s1 ∈ qkdID ` ⋃(bridgeIDs ` nodes) ∧
      r1 ∈ ⋃(bridgeIDs ` nodes) ∧
      network_has_msg s s1 r1 (KeyResponse keyID keyVal)
      ⟶ qkd_has_key s keyID keyVal)›

definition qkd_layer_consistent where
  ‹qkd_layer_consistent s ⟷
    (∀keyID keyVal1 keyVal2.
      qkd_has_key s keyID keyVal1 ∧
      qkd_has_key s keyID keyVal2
      ⟶ keyVal1 = keyVal2)›

end