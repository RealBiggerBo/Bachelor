theory QKD_inv_kme_app_buffer_sent
  imports QKD_inv_def QKD_System_Def QKD_System_Helpers
          QKD_inv_kme_store_key_sent
          QKD_inv_kme_store_partnerField_valid
          QKD_inv_kme_kme_sent
begin

context QKD_Network
begin

lemma inv_kme_app_buffer_sent:
  shows "invariant System.ioa (kme_app_buffer_sent nodes appID kmeID)"
proof (induction rule: invariantI)
  case (1 s)
  then show ?case
  proof (cases rule: starts_of_System)
    case (1 apps kmes bridges qkd net)
    then show ?thesis
      unfolding kme_app_buffer_sent_def by force
  qed
next
  case (2 s t a)
  then show ?case
  proof (induction rule: System_step_induct)
    case (Kme_GetKey_Reserved apps kmes bridges qkd net kmes' net' n sender store keyID val conf res saeID route saeToKme bridgeIDs msgs)
    then have "kme_store_key_sent nodes kmeID s"
      using inv_kme_store_key_sent 2(1) unfolding invariant_def by fast
    then have "qkd_has_key s keyID val"
      using Kme_GetKey_Reserved(2,4,9,10) kme_has_key.simps(2) unfolding kme_store_key_sent_def
      by (metis (no_types, lifting) fst_conv snd_conv)
    then show ?case
      using 2(2) Kme_GetKey_Reserved(2,3,4,10,11)
      unfolding kme_app_buffer_sent_def by auto
  next
    case (Kme_GetKeyWithID_IDFound apps kmes bridges qkd net kmes' net' n sender host store keyID val saeToKme bridgeIDs masterSae route msgs)
    then have "kme_store_key_sent nodes kmeID s"
      using inv_kme_store_key_sent 2(1) unfolding invariant_def by fast
    then have "qkd_has_key t keyID val"
      using Kme_GetKeyWithID_IDFound(2,3,4,9,10) kme_has_key.simps(1) unfolding kme_store_key_sent_def
      by (metis (no_types, opaque_lifting) fst_conv snd_conv)
    then show ?case
      using 2(2) Kme_GetKeyWithID_IDFound(2,3,4,10,11)
      unfolding kme_app_buffer_sent_def by auto
  next
    case (Kme_KMGetKeyWithID_IDFound apps kmes bridges qkd net kmes' net' n masterSae keyID keyID2 slaveSae store route saeToKme bridgeIDs kmeIDs msgs sender val val2)
    have "kme_store_partnerField_valid nodes kmeID s"
      using inv_kme_store_partnerField_valid 2(1) unfolding invariant_def by fast
    then have "sender \<noteq> appID n"
      using Kme_KMGetKeyWithID_IDFound(2,4,10,11) kme_get_store.simps disjoint_ids unfolding kme_store_partnerField_valid_def disjnt_def by fastforce
    then show ?case
      using 2(2) Kme_KMGetKeyWithID_IDFound(2,3,4,11,12)
      unfolding kme_app_buffer_sent_def by auto
  next
    case (Kme_KMGetKeyWithID_IDNotFound_Return apps kmes bridges qkd net kmes' net' n nextKme prevKme keyID keyVal' store keyID2 val2 keyID3 val3 masterSae route saeToKme bridgeIDs kmeIDs msgs slaveSae)
    have "kme_store_partnerField_valid nodes kmeID s"
      using inv_kme_store_partnerField_valid 2(1) unfolding invariant_def by fast
    then have "prevKme \<in> kmeID ` nodes"
      using Kme_KMGetKeyWithID_IDNotFound_Return(2,4,6,7,9,11,12) unfolding kme_store_partnerField_valid_def by fastforce
    then have "prevKme \<noteq> appID n"
      using disjoint_ids unfolding disjnt_def by fast
    then show ?case
      using 2(2) Kme_KMGetKeyWithID_IDNotFound_Return(2,3,4,11,12)
      unfolding kme_app_buffer_sent_def by auto
  next
    case (Kme_GetKeyWithID_IDNotFound_Return apps kmes bridges qkd net kmes' net' n nextKme keyID keyVal' store keyID2 val2 masterSae sender route saeToKme bridgeIDs kmeIDs msgs)
    have "kme_kme_sent nodes kmeID dec s"
      using 2(1) inv_kme_kme_sent unfolding invariant_def by fast
    moreover have "nextKme \<in> kmeID ` nodes"
    proof -
      have "kme_store_partnerField_valid nodes kmeID s"
        using inv_kme_store_partnerField_valid 2(1) unfolding invariant_def by fast
      moreover have "kme_get_store (kme s n) keyID2 = Some (Some val2, nextKme, True, None)"
        using Kme_GetKeyWithID_IDNotFound_Return(2,9,10) by auto
      ultimately show ?thesis
        using Kme_GetKeyWithID_IDNotFound_Return(4) unfolding kme_store_partnerField_valid_def by fast
    qed
    moreover have "network_has_msg s nextKme (kmeID n) (KMKeyResponse keyID2 keyID keyVal')"
      using Kme_GetKeyWithID_IDNotFound_Return(2,8) by (auto split: if_splits)
    moreover have "qkd_has_key s keyID2 val2"
    proof -
      have "kme_store_key_sent nodes kmeID s"
        using inv_kme_store_key_sent 2(1) unfolding invariant_def by fast
      moreover have "kme_has_key (kme s n) keyID2 val2"
        using Kme_GetKeyWithID_IDNotFound_Return(2,9,10) by auto
      ultimately show ?thesis
        using Kme_GetKeyWithID_IDNotFound_Return(4) unfolding kme_store_key_sent_def by fast
    qed
    ultimately have "qkd_has_key s keyID (dec keyVal' val2)"
      using Kme_GetKeyWithID_IDNotFound_Return(2,3,4) unfolding kme_app_buffer_sent_def kme_kme_msg_sent_def by blast
    then show ?case
      using 2(2) Kme_GetKeyWithID_IDNotFound_Return(2,3,10,11) unfolding kme_app_buffer_sent_def by auto
  next
    case (Qkd_GetKeyWithID_Reserve apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
    have "\<And>keyID keyVal. qkd_has_key s keyID keyVal \<longleftrightarrow> qkd_has_key t keyID keyVal"
      using Qkd_GetKeyWithID_Reserve(2,3,7,9,10,11) by force
    then show ?case 
      using 2(2) Qkd_GetKeyWithID_Reserve(2,3) unfolding kme_app_buffer_sent_def by simp
  next
    case (Qkd_Send apps kmes bridges qkd net qkd' net' pid gen sent rcpt keyID keyVal)
    have "\<And>keyID keyVal. qkd_has_key s keyID keyVal \<longleftrightarrow> qkd_has_key t keyID keyVal"
      using Qkd_Send(2,3,7,9,10) by force
    then show ?case 
      using 2(2) Qkd_Send(2,3) unfolding kme_app_buffer_sent_def by simp
  qed
  (use 2(2) in \<open>auto simp: kme_app_buffer_sent_def\<close>)
qed

end

end