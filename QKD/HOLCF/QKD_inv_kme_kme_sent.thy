theory QKD_inv_kme_kme_sent
  imports QKD_inv_def QKD_System_Def QKD_System_Helpers
          QKD_inv_kme_msg_KMKeyResponse_field_valid
          QKD_inv_qkd_layer_consistent
          QKD_inv_kme_store_partnerField_valid
begin

context QKD_Network
begin

(* ---------- helper lemmas (msg) ---------- *)

lemma kme_kme_msg_sent_helper_receive:
  assumes "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps', kmes', bridges', qkd, net')"
    and "net' = rmv_msg net sender rcpt msg"
    and "can_send net sender rcpt msg"
    and "kme_kme_msg_sent nodes kmeID dec s"
  shows "kme_kme_msg_sent nodes kmeID dec t"
  unfolding kme_kme_msg_sent_def
proof(intro allI impI)
  fix s1 r1 encKeyID keyID keyVal' encKeyVal
  assume assm:"s1 \<in> kmeID ` nodes \<and>
          r1 \<in> kmeID ` nodes \<and>
          network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal') \<and> 
          qkd_has_key t encKeyID encKeyVal"
  then have "network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
    using assms(1-4) apply(auto split: if_splits)
    using image_eqI list.set_sel(2) by fast+
  moreover have "qkd_has_key s encKeyID encKeyVal"
    using assms(1,2) assm by simp
  ultimately have "qkd_has_key s keyID (dec keyVal' encKeyVal)"
    using assm assms(5) unfolding kme_kme_msg_sent_def by meson
  then show "qkd_has_key t keyID (dec keyVal' encKeyVal)"
    using assms(1,2) by force
qed

lemma kme_kme_msg_sent_helper_send:
  assumes "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps', kmes', bridges', qkd, net')"
    and "net' = add_msg net sender rcpt msg"
    and "sender \<notin> kmeID ` nodes"
    and "kme_kme_msg_sent nodes kmeID dec s"
  shows "kme_kme_msg_sent nodes kmeID dec t"
  unfolding kme_kme_msg_sent_def
proof(intro allI impI)
  fix s1 r1 encKeyID keyID keyVal' encKeyVal
  assume assm:"s1 \<in> kmeID ` nodes \<and>
          r1 \<in> kmeID ` nodes \<and>
          network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal') \<and> 
          qkd_has_key t encKeyID encKeyVal"
  then have "network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
    using assms(1-4) by(auto split: if_splits)
  moreover have "qkd_has_key s encKeyID encKeyVal"
    using assms(1,2) assm by simp
  ultimately have "qkd_has_key s keyID (dec keyVal' encKeyVal)"
    using assm assms(5) unfolding kme_kme_msg_sent_def by meson
  then show "qkd_has_key t keyID (dec keyVal' encKeyVal)"
    using assms(1,2) by force
qed

lemma network_has_msg_add_msg:
  "network_has_msg (apps, kmes', bridges, qkd, add_msg net a b m) s1 r1 m1 \<Longrightarrow>
   network_has_msg (apps, kmes, bridges, qkd, net) s1 r1 m1 \<or> (s1 = a \<and> r1 = b \<and> m1 = m)"
  by (auto split: if_splits)

lemma kme_kme_msg_sent_helper_qkd:
  assumes "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps, kmes, bridges, qkd', net')"
    and net_old: "\<And>s1 r1 encKeyID keyID keyVal'. 
          \<lbrakk>s1 \<in> kmeID ` nodes; r1 \<in> kmeID ` nodes;
          network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal')\<rbrakk> \<Longrightarrow>
          network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
    and qkd_mono: "\<And>k v. qkd_has_key s k v \<Longrightarrow> qkd_has_key t k v"
    and qkd_back: "\<And>s1 r1 encKeyID keyID keyVal' encKeyVal.
          \<lbrakk>s1 \<in> kmeID ` nodes; r1 \<in> kmeID ` nodes;
          network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal');
          qkd_has_key t encKeyID encKeyVal\<rbrakk> \<Longrightarrow>
          qkd_has_key s encKeyID encKeyVal"
    and inv: "kme_kme_msg_sent nodes kmeID dec s"
  shows "kme_kme_msg_sent nodes kmeID dec t"
  unfolding kme_kme_msg_sent_def
proof(intro allI impI)
  fix s1 r1 encKeyID keyID keyVal' encKeyVal
  assume assm: "s1 \<in> kmeID ` nodes \<and>
          r1 \<in> kmeID ` nodes \<and>
          network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal') \<and>
          qkd_has_key t encKeyID encKeyVal"
  have msg_s: "network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
    using net_old assm by blast
  have key_s: "qkd_has_key s encKeyID encKeyVal"
    using qkd_back assm by blast
  have "qkd_has_key s keyID (dec keyVal' encKeyVal)"
    using inv assm msg_s key_s unfolding kme_kme_msg_sent_def by meson
  then show "qkd_has_key t keyID (dec keyVal' encKeyVal)"
    using qkd_mono by blast
qed

(* ---------- helper lemmas (buffer) ---------- *)

lemma network_has_msg_rmv_msg:
  assumes "net' = rmv_msg net sender rcpt msg"
    and "can_send net sender rcpt msg"
    and "network_has_msg (apps, kmes', bridges, qkd, net') s1 r1 m"
  shows "network_has_msg (apps, kmes, bridges, qkd, net) s1 r1 m"
  using assms list.set_sel(2) by (auto split: if_splits)

lemma kme_kme_buffer_sent_helper_kme:
  assumes "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps, kmes', bridges, qkd, net')"
    and "kmes n = IoaState state msgs"
    and "kmes' = kmes(n := IoaState state' (msgs \<union> newMsgs))"
    and "net' = rmv_msg net sender rcpt msg"
    and "can_send net sender rcpt msg"
    and new: "\<And>n2 encKeyID keyID keyVal' encKeyVal.
        \<lbrakk>n2 \<in> nodes;
         (kmeID n, kmeID n2, KMKeyResponse encKeyID keyID keyVal') \<in> newMsgs;
         qkd_has_key s encKeyID encKeyVal\<rbrakk>
        \<Longrightarrow> qkd_has_key s keyID (dec keyVal' encKeyVal)"
    and "kme_kme_buffer_sent nodes kmeID dec s"
  shows "kme_kme_buffer_sent nodes kmeID dec t"
  unfolding kme_kme_buffer_sent_def
proof (intro allI impI, elim conjE)
  fix n1 n2 st ms encKeyID keyID keyVal' encKeyVal
  assume n1: "n1 \<in> nodes" and n2: "n2 \<in> nodes"
    and kt: "kme t n1 = IoaState st ms"
    and m: "(kmeID n1, kmeID n2, KMKeyResponse encKeyID keyID keyVal') \<in> ms"
    and k: "qkd_has_key t encKeyID encKeyVal"
  have qk: "\<And>k v. qkd_has_key t k v \<longleftrightarrow> qkd_has_key s k v"
    using assms(1,2) by simp
  have ktk: "kme t n1 = kmes' n1" using assms(2) by simp
  from k qk have ks: "qkd_has_key s encKeyID encKeyVal" by simp
  have "qkd_has_key s keyID (dec keyVal' encKeyVal)"
  proof (cases "n1 = n")
    case True
    with ktk kt assms(4) have ms_eq: "ms = msgs \<union> newMsgs" by simp
    with m have "(kmeID n, kmeID n2, KMKeyResponse encKeyID keyID keyVal') \<in> msgs
        \<or> (kmeID n, kmeID n2, KMKeyResponse encKeyID keyID keyVal') \<in> newMsgs"
      using True by auto
    then show ?thesis
    proof
      assume old: "(kmeID n, kmeID n2, KMKeyResponse encKeyID keyID keyVal') \<in> msgs"
      have "kme s n = IoaState state msgs" using assms(1,3) by simp
      with assms(8)[unfolded kme_kme_buffer_sent_def] n1 n2 old ks True
      show ?thesis by blast
    next
      assume "(kmeID n, kmeID n2, KMKeyResponse encKeyID keyID keyVal') \<in> newMsgs"
      with new n2 ks show ?thesis by blast
    qed
  next
    case False
    with ktk kt assms(4) have "kme s n1 = IoaState st ms"
      using assms(1,3) by simp
    with assms(8)[unfolded kme_kme_buffer_sent_def] n1 n2 m ks
    show ?thesis by blast
  qed
  then show "qkd_has_key t keyID (dec keyVal' encKeyVal)" using qk by simp
qed

(* ---------- combined invariant ---------- *)

lemma inv_kme_kme_sent:
  shows "invariant System.ioa (kme_kme_sent nodes kmeID dec)"
proof (induction rule: invariantI)
  case (1 s)
  then show ?case
  proof (cases rule: starts_of_System)
    case (1 apps kmes bridges qkd net)
    then show ?thesis
      unfolding kme_kme_msg_sent_def kme_kme_buffer_sent_def by force
  qed
next
  case (2 s t a)
  have ih_msg: "kme_kme_msg_sent nodes kmeID dec s"
    using 2(2) by (rule conjunct1)
  have ih_buf: "kme_kme_buffer_sent nodes kmeID dec s"
    using 2(2) by (rule conjunct2)
  from 2 show ?case
  proof (induction rule: System_step_induct)
    (* ===== App / Bridge / Network cases ===== *)
    case (App_Master_RequestKey apps kmes bridges qkd net apps' net' n sae kme keys msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using App_Master_RequestKey ih_msg by (auto simp: kme_kme_msg_sent_def)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using App_Master_RequestKey ih_buf by (auto simp: kme_kme_buffer_sent_def)
    show ?case using hm hb by blast
  next
    case (App_Send apps kmes bridges qkd net apps' net' n msgs rcpt msg appState)
    have "appID n \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    then have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using ih_msg App_Send by (auto simp: kme_kme_msg_sent_helper_send)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using App_Send ih_buf by (auto simp: kme_kme_buffer_sent_def)
    show ?case using hm hb by blast
  next
    case (Bridge_Tick_GetKey apps kmes bridges qkds net bridges' net' n b slaveBridge otherKme qkd kme msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Bridge_Tick_GetKey ih_msg by (auto simp: kme_kme_msg_sent_def)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using Bridge_Tick_GetKey ih_buf by (auto simp: kme_kme_buffer_sent_def)
    show ?case using hm hb by blast
  next
    case (Bridge_Send apps kmes bridges qkds net bridges' net' n b msgs rcpt msg bridgeState)
    then have "b \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    then have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using ih_msg Bridge_Send by (auto simp: kme_kme_msg_sent_helper_send)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using Bridge_Send ih_buf by (auto simp: kme_kme_buffer_sent_def)
    show ?case using hm hb by blast
  next
    case (Network_Ext_Send apps kmes bridges qkd net net' sender rcpt msg all)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Network_Ext_Send ih_msg by (auto simp: kme_kme_msg_sent_def)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using Network_Ext_Send ih_buf by (auto simp: kme_kme_buffer_sent_def)
    show ?case using hm hb by blast
  next
    (* ===== KME receive cases ===== *)
    case (Kme_KMPost_NewKeyVal apps kmes bridges qkd net kmes' net' n sender otherKme keyID keyVal store route saeToKme bridgeIDs kmeIDs msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_KMPost_NewKeyVal ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_KMPost_NewKeyVal(2,3,10,11,7,8)] ih_buf by blast
    show ?case using hm hb by blast
  next
    case (Kme_KMPut_Confirm apps kmes bridges qkd net kmes' net' n sender otherKme keyID store route saeToKme bridgeIDs kmeIDs msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_KMPut_Confirm ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_KMPut_Confirm(2,3,10) _ Kme_KMPut_Confirm(7,8)] ih_buf Kme_KMPut_Confirm(11) by force
    show ?case using hm hb by blast
  next
    case (Kme_GetKey apps kmes bridges qkd net kmes' net' n sender host slaveSae store route saeToKme bridgeIDs kmeIDs msgs keyID val)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_GetKey ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_GetKey(2,3,10,11,7,8)] ih_buf by blast
    show ?case using hm hb by blast
  next
    case (Kme_KMPut_Reserve apps kmes bridges qkd net kmes' net' n sender otherKme slaveSae store route saeToKme bridgeIDs kmeIDs msgs keyID)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_KMPut_Reserve ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_KMPut_Reserve(2,3,10,11,7,8)] ih_buf by blast
    show ?case using hm hb by blast
  next
    case (Kme_GetKey_Reserved apps kmes bridges qkd net kmes' net' n sender store keyID val conf res saeID route saeToKme bridgeIDs kmeIDs msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_GetKey_Reserved ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_GetKey_Reserved(2,3,10,11,7,8)] ih_buf by blast
    show ?case using hm hb by blast
  next
    case (Kme_GetKeyWithID_IDFound apps kmes bridges qkd net kmes' net' n sender host store keyID val saeToKme bridgeIDs kmeIDs masterSae route msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_GetKeyWithID_IDFound ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_GetKeyWithID_IDFound(2,3,10,11,7,8)] ih_buf by blast
    show ?case using hm hb by blast
  next
    case (Kme_GetKeyWithID_IDNotFound apps kmes bridges qkd net kmes' net' n sender host masterSae keyID store route nextKme keyID2 val2 saeToKme bridgeIDs kmeIDs msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_GetKeyWithID_IDNotFound ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_GetKeyWithID_IDNotFound(2,3,12,13,7,8)] ih_buf by blast
    show ?case using hm hb by blast
  next
    case (Kme_GetKeyWithID_IDNotFound_Reserved apps kmes bridges qkd net kmes' net' n nextKme masterSae slaveSae keyID keyID2 store route saeToKme bridgeIDs kmeIDs msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_GetKeyWithID_IDNotFound_Reserved ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_GetKeyWithID_IDNotFound_Reserved(2,3,9,10,7,8)] ih_buf by blast
    show ?case using hm hb by blast
  next
    case (Kme_GetKeyWithID_IDNotFound_Return apps kmes bridges qkd net kmes' net' n nextKme keyID keyVal' store keyID2 val2 masterSae sender route saeToKme bridgeIDs kmeIDs msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_GetKeyWithID_IDNotFound_Return ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_GetKeyWithID_IDNotFound_Return(2,3,10,11,7,8)] ih_buf by blast
    show ?case using hm hb by blast
  next
    case (Kme_KMGetKeyWithID_IDNotFound apps kmes bridges qkd net kmes' net' n nextKme masterSae keyID keyID2 slaveSae store val2 sender route keyID3 val3 saeToKme bridgeIDs kmeIDs msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_KMGetKeyWithID_IDNotFound ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_KMGetKeyWithID_IDNotFound(2,3,13,14,7,8)] ih_buf by blast
    show ?case using hm hb by blast
  next
    case (Kme_KMGetKeyWithID_IDNotFound_Reserved apps kmes bridges qkd net kmes' net' n nextKme prevKme masterSae keyID keyID2 slaveSae store route keyID3 saeToKme bridgeIDs kmeIDs msgs)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_KMGetKeyWithID_IDNotFound_Reserved ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using kme_kme_buffer_sent_helper_kme[OF Kme_KMGetKeyWithID_IDNotFound_Reserved(2,3,9,10,7,8)] ih_buf by blast
    show ?case using hm hb by blast
  next
    case (Kme_KMGetKeyWithID_IDFound apps kmes bridges qkd net kmes' net' n masterSae keyID keyID2 slaveSae store route saeToKme bridgeIDs kmeIDs msgs sender val val2)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_KMGetKeyWithID_IDFound ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
    proof -
      have inv_store: "kme_store_key_sent nodes kmeID s"
        using inv_kme_store_key_sent 2(1) unfolding invariant_def by fast
      have inv_qkd: "qkd_layer_consistent s"
        using inv_qkd_layer_consistent 2(1) unfolding invariant_def by fast
      have kmeS: "kme s n = IoaState (Kme store route saeToKme bridgeIDs kmeIDs) msgs"
        using Kme_KMGetKeyWithID_IDFound(2,4,11) by simp
      have hk: "kme_has_key (kme s n) keyID2 val2"
        using kmeS Kme_KMGetKeyWithID_IDFound(10) by auto
      have qv2: "qkd_has_key s keyID2 val2"
        using inv_store hk Kme_KMGetKeyWithID_IDFound(4)
        unfolding kme_store_key_sent_def by blast
      have "\<And>keyVal. qkd_has_key s keyID2 keyVal \<Longrightarrow> keyVal = val2"
        using qv2 inv_qkd unfolding qkd_layer_consistent_def by blast
      moreover have "qkd_has_key s keyID val"
        using inv_store Kme_KMGetKeyWithID_IDFound(2,4,9,11) unfolding kme_store_key_sent_def 
        by (auto; metis kme_has_key.simps(1))
      ultimately show ?thesis 
        using kme_kme_buffer_sent_helper_kme[OF Kme_KMGetKeyWithID_IDFound(2,3,11,12,7,8) _ ih_buf]
        cipher_correctness Un_iff qkd_layer_state.inject
        by (metis Pair_inject msg.inject(8) singleton_iff)
    qed
    show ?case using hm hb by blast
  next
    case (Kme_KMGetKeyWithID_IDNotFound_Return apps kmes bridges qkd net kmes' net' n nextKme prevKme keyID keyVal' store keyID2 val2 keyID3 val3 masterSae route saeToKme bridgeIDs kmeIDs msgs slaveSae)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
      using Kme_KMGetKeyWithID_IDNotFound_Return ih_msg by (auto simp: kme_kme_msg_sent_helper_receive)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
    proof -
      have inv_store: "kme_store_key_sent nodes kmeID s"
        using inv_kme_store_key_sent 2(1) unfolding invariant_def by fast
      have inv_qkd: "qkd_layer_consistent s"
        using inv_qkd_layer_consistent 2(1) unfolding invariant_def by fast
      have "kme_store_partnerField_valid nodes kmeID s"
        using inv_kme_store_partnerField_valid 2(1) unfolding invariant_def by fast
      then have nxt: "nextKme \<in> kmeID ` nodes"
        using Kme_KMGetKeyWithID_IDNotFound_Return(2,4,10,11) unfolding kme_store_partnerField_valid_def by fastforce
      have inv_msg: "kme_kme_msg_sent nodes kmeID dec s"
        by (rule ih_msg)
      have kmeS: "kme s n = IoaState (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs) msgs"
        using Kme_KMGetKeyWithID_IDNotFound_Return(2,11) by simp
      have hk2: "kme_has_key (kme s n) keyID2 val2"
        using kmeS Kme_KMGetKeyWithID_IDNotFound_Return(9) by auto
      have hk3: "kme_has_key (kme s n) keyID3 val3"
        using kmeS Kme_KMGetKeyWithID_IDNotFound_Return(10) by auto
      have qv2: "qkd_has_key s keyID2 val2"
        using inv_store hk2 Kme_KMGetKeyWithID_IDNotFound_Return(4)
        unfolding kme_store_key_sent_def by blast
      have qv3: "qkd_has_key s keyID3 val3"
        using inv_store hk3 Kme_KMGetKeyWithID_IDNotFound_Return(4)
        unfolding kme_store_key_sent_def by blast
      have c2: "\<And>keyVal. qkd_has_key s keyID2 keyVal \<Longrightarrow> keyVal = val2"
        using qv2 inv_qkd unfolding qkd_layer_consistent_def by blast
      have msg_s: "network_has_msg s nextKme (kmeID n) (KMKeyResponse keyID3 keyID keyVal')"
        using Kme_KMGetKeyWithID_IDNotFound_Return(2,8)
        apply (cases "net (nextKme, kmeID n)") by auto
      have hq: "qkd_has_key s keyID (dec keyVal' val3)"
        using inv_msg[unfolded kme_kme_msg_sent_def] nxt msg_s qv3
          Kme_KMGetKeyWithID_IDNotFound_Return(4)
        by blast
      have dd: "dec (enc (dec keyVal' val3) val2) val2 = dec keyVal' val3"
        using cipher_correctness by blast
      have new: "\<And>n2 encKeyID keyIDa keyVal'a encKeyVal.
          \<lbrakk>n2 \<in> nodes;
           (kmeID n, kmeID n2, KMKeyResponse encKeyID keyIDa keyVal'a)
             \<in> {(kmeID n, prevKme, KMKeyResponse keyID2 keyID (enc (dec keyVal' val3) val2))};
           qkd_has_key s encKeyID encKeyVal\<rbrakk>
          \<Longrightarrow> qkd_has_key s keyIDa (dec keyVal'a encKeyVal)"
      proof -
        fix n2 encKeyID keyIDa keyVal'a encKeyVal
        assume "(kmeID n, kmeID n2, KMKeyResponse encKeyID keyIDa keyVal'a)
            \<in> {(kmeID n, prevKme, KMKeyResponse keyID2 keyID (enc (dec keyVal' val3) val2))}"
          and "qkd_has_key s encKeyID encKeyVal"
        then have e: "encKeyID = keyID2" "keyIDa = keyID"
            "keyVal'a = enc (dec keyVal' val3) val2" "qkd_has_key s keyID2 encKeyVal"
          by auto
        with c2 have "encKeyVal = val2" by blast
        with e dd hq show "qkd_has_key s keyIDa (dec keyVal'a encKeyVal)" by simp
      qed
      show ?thesis
        by (rule kme_kme_buffer_sent_helper_kme[OF
            Kme_KMGetKeyWithID_IDNotFound_Return(2,3,11,12,7,8) new ih_buf])
    qed
    show ?case using hm hb by blast
  next
    (* ===== KME send ===== *)
    case (Kme_Send apps kmes bridges qkd net kmes' net' n msgs rcpt msg appState)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
    proof -
      have tt: "t = (apps, kmes', bridges, qkd, add_msg net (kmeID n) rcpt msg)"
        using Kme_Send by simp
      have qk: "\<And>k v. qkd_has_key t k v \<longleftrightarrow> qkd_has_key s k v"
        using Kme_Send by simp
      show ?thesis
        unfolding kme_kme_msg_sent_def
      proof (intro allI impI)
        fix s1 r1 encKeyID keyID keyVal' encKeyVal
        assume asm: "s1 \<in> kmeID ` nodes \<and> r1 \<in> kmeID ` nodes \<and>
          network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal') \<and>
          qkd_has_key t encKeyID encKeyVal"
        then have old_or_new:
          "network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal') \<or>
           (s1 = kmeID n \<and> r1 = rcpt \<and> KMKeyResponse encKeyID keyID keyVal' = msg)"
          using network_has_msg_add_msg tt Kme_Send by meson
        from asm qk have key_s: "qkd_has_key s encKeyID encKeyVal" by simp
        from old_or_new show "qkd_has_key t keyID (dec keyVal' encKeyVal)"
        proof
          (* message was already in the network: old invariant *)
          assume old: "network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
          then have "qkd_has_key s keyID (dec keyVal' encKeyVal)"
            using ih_msg asm key_s unfolding kme_kme_msg_sent_def by meson
          then show ?thesis using qk by simp
        next
          (* message is the one we just sent: it came from our buffer *)
          assume new: "s1 = kmeID n \<and> r1 = rcpt \<and> KMKeyResponse encKeyID keyID keyVal' = msg"
          from asm obtain n2 where n2: "n2 \<in> nodes" "r1 = kmeID n2" by auto
          have "qkd_has_key s keyID (dec keyVal' encKeyVal)"
            using ih_buf Kme_Send new n2 key_s
            unfolding kme_kme_buffer_sent_def by force
          then show ?thesis using qk by simp
        qed
      qed
    qed
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
    proof -
      have "\<forall>n1 n2 state msgs encKeyID keyID keyVal' encKeyVal.
         n1 \<in> nodes -{n} \<and>
         n2 \<in> nodes \<and>
         kme t n1 = IoaState state msgs \<and>
         (kmeID n1, kmeID n2, KMKeyResponse encKeyID keyID keyVal') \<in> msgs \<and> qkd_has_key t encKeyID encKeyVal \<longrightarrow>
         qkd_has_key t keyID (dec keyVal' encKeyVal)"
        using Kme_Send ih_buf unfolding kme_kme_buffer_sent_def by auto
      moreover have "\<forall>n1 n2 state msgs encKeyID keyID keyVal' encKeyVal.
         n1 \<in> {n} \<and>
         n2 \<in> nodes \<and>
         kme t n1 = IoaState state msgs \<and>
         (kmeID n1, kmeID n2, KMKeyResponse encKeyID keyID keyVal') \<in> msgs \<and> qkd_has_key t encKeyID encKeyVal \<longrightarrow>
         qkd_has_key t keyID (dec keyVal' encKeyVal)"
        using Kme_Send ih_buf unfolding kme_kme_buffer_sent_def
        by (smt (verit) DiffD1 fun_upd_same ioa_state.inject singletonD split_pairs)
      ultimately show ?thesis 
        unfolding kme_kme_buffer_sent_def by fast
    qed
    show ?case using hm hb by blast
  next
    (* ===== QKD layer ===== *)
    case (Qkd_GetKey_Gen apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
    proof -
      have "\<And>s1 r1 encKeyID keyID keyVal'.
        \<lbrakk>s1 \<in> kmeID ` nodes; r1 \<in> kmeID ` nodes;
        network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal')\<rbrakk> \<Longrightarrow>
        network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
        using Qkd_GetKey_Gen(2,3,8,9) apply (auto split: if_splits)
        using image_eqI list.set_sel(2) by meson
      moreover have "\<And>k v. qkd_has_key s k v \<Longrightarrow> qkd_has_key t k v"
        using Qkd_GetKey_Gen(2,3,10,11) by auto
      moreover have fv: "kme_msg_KMKeyResponse_field_valid nodes kmeID s"
        using inv_kme_msg_KMKeyResponse_field_valid 2(1) unfolding invariant_def by fast
      then have "\<And>s1 r1 encKeyID keyID' keyVal' encKeyVal.
        \<lbrakk>s1 \<in> kmeID ` nodes; r1 \<in> kmeID ` nodes;
        network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID' keyVal');
        qkd_has_key t encKeyID encKeyVal\<rbrakk> \<Longrightarrow> qkd_has_key s encKeyID encKeyVal"
      proof -
        fix s1 r1 encKeyID keyID' keyVal' encKeyVal
        assume a: "s1 \<in> kmeID ` nodes" "r1 \<in> kmeID ` nodes"
          "network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID' keyVal')"
          "qkd_has_key t encKeyID encKeyVal"
        then obtain v where v: "qkd_has_key s encKeyID v"
          using calculation(1) fv
          unfolding kme_msg_KMKeyResponse_field_valid_def by meson
        moreover have "\<And>keyVal. \<not>qkd_has_key s keyID keyVal"
          using Qkd_GetKey_Gen(2,7,10) by force
        ultimately have "encKeyID \<noteq> keyID"
          by meson
        then show "qkd_has_key s encKeyID encKeyVal"
          using a(4) Qkd_GetKey_Gen by simp
      qed
      ultimately show ?thesis
        using kme_kme_msg_sent_helper_qkd[OF Qkd_GetKey_Gen(2,3)] ih_msg by blast
    qed
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
    proof -
      have fv: "kme_buffer_msg_KMKeyResponse_field_valid nodes kmeID s"
        using inv_kme_buffer_msg_KMKeyResponse_field_valid 2(1) unfolding invariant_def by fast
      show ?thesis
        unfolding kme_kme_buffer_sent_def
      proof (intro allI impI, elim conjE)
        fix n1 n2 state msgs encKeyID keyID' keyVal' encKeyVal
        assume n1: "n1 \<in> nodes" and n2: "n2 \<in> nodes"
          and kt: "kme t n1 = IoaState state msgs"
          and m: "(kmeID n1, kmeID n2, KMKeyResponse encKeyID keyID' keyVal') \<in> msgs"
          and k: "qkd_has_key t encKeyID encKeyVal"
        have ks: "kme s n1 = IoaState state msgs"
          using kt Qkd_GetKey_Gen by simp
        (* the encryption key already existed in s, so it is not the fresh keyID *)
        from fv[unfolded kme_buffer_msg_KMKeyResponse_field_valid_def] n1 ks m
        obtain v where "qkd_has_key s encKeyID v" by blast
        then have ne: "encKeyID \<noteq> keyID"
          using Qkd_GetKey_Gen by (metis (no_types, opaque_lifting) fst_eqD image_iff qkd_layer_state.inject snd_eqD)
        (* hence it is an old key, so it was already there in s *)
        have "qkd_has_key s encKeyID encKeyVal"
          using k ne Qkd_GetKey_Gen by auto
        (* old invariant for the buffer message *)
        then have "qkd_has_key s keyID' (dec keyVal' encKeyVal)"
          using ih_buf[unfolded kme_kme_buffer_sent_def] n1 n2 ks m by blast
        (* qkd only grows *)
        then show "qkd_has_key t keyID' (dec keyVal' encKeyVal)"
          using Qkd_GetKey_Gen by auto
      qed
    qed
    show ?case using hm hb by blast
  next
    case (Qkd_GetKeyWithID_Reserve apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
    proof -
      have "\<And>s1 r1 encKeyID keyID keyVal'.
        \<lbrakk>s1 \<in> kmeID ` nodes; r1 \<in> kmeID ` nodes;
        network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal')\<rbrakk> \<Longrightarrow>
        network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
        using Qkd_GetKeyWithID_Reserve(2,3,8,9) apply (auto split: if_splits)
        using image_eqI list.set_sel(2) by meson
      moreover have "\<And>k v. qkd_has_key s k v \<Longrightarrow> qkd_has_key t k v"
        using Qkd_GetKeyWithID_Reserve(2,3,10,11) by auto
      moreover have "\<And>s1 r1 encKeyID keyID' keyVal' encKeyVal.
        \<lbrakk>s1 \<in> kmeID ` nodes; r1 \<in> kmeID ` nodes;
        network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID' keyVal');
        qkd_has_key t encKeyID encKeyVal\<rbrakk> \<Longrightarrow> qkd_has_key s encKeyID encKeyVal"
        using Qkd_GetKeyWithID_Reserve(2,3,7,8,9,10,11) by auto
      ultimately show ?thesis
        using kme_kme_msg_sent_helper_qkd[OF Qkd_GetKeyWithID_Reserve(2,3)] ih_msg by blast
    qed
    have qk: "\<And>keyID keyVal. qkd_has_key t keyID keyVal = qkd_has_key s keyID keyVal"
      using Qkd_GetKeyWithID_Reserve by auto
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using qk ih_buf Qkd_GetKeyWithID_Reserve(2,3) unfolding kme_kme_buffer_sent_def by auto
    show ?case using hm hb by blast
  next
    case (Qkd_Send apps kmes bridges qkd net qkd' net' pid gen sent rcpt keyID keyVal)
    have hm: "kme_kme_msg_sent nodes kmeID dec t"
    proof -
      have "\<And>s1 r1 encKeyID keyID keyVal'.
        \<lbrakk>s1 \<in> kmeID ` nodes; r1 \<in> kmeID ` nodes;
        network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal')\<rbrakk> \<Longrightarrow>
        network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
        using Qkd_Send(2,3,8) by (auto split: if_splits)
      moreover have "\<And>k v. qkd_has_key s k v \<Longrightarrow> qkd_has_key t k v"
        using Qkd_Send(2,3,7,9,10) by force
      moreover have "\<And>s1 r1 encKeyID keyID' keyVal' encKeyVal.
        \<lbrakk>s1 \<in> kmeID ` nodes; r1 \<in> kmeID ` nodes;
        network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID' keyVal');
        qkd_has_key t encKeyID encKeyVal\<rbrakk> \<Longrightarrow> qkd_has_key s encKeyID encKeyVal"
        using Qkd_Send(2,3,7,9,10) by force
      ultimately show ?thesis
        using kme_kme_msg_sent_helper_qkd[OF Qkd_Send(2,3)] ih_msg by blast
    qed
    have qk: "\<And>keyID keyVal. qkd_has_key t keyID keyVal = qkd_has_key s keyID keyVal"
      using Qkd_Send
      by (smt (verit) Un_Diff_cancel2 Un_insert_left Un_insert_right image_insert insert_Diff1 qkd_layer_state.inject split_pairs
          sup_bot.right_neutral sup_bot_left)
    have hb: "kme_kme_buffer_sent nodes kmeID dec t"
      using qk ih_buf Qkd_Send(2,3) unfolding kme_kme_buffer_sent_def by auto
    show ?case using hm hb by blast
  qed
    (use ih_msg ih_buf in
      \<open>auto simp: kme_kme_msg_sent_helper_receive kme_kme_buffer_sent_def\<close>)
qed

(* ---------- the two original invariants as corollaries ---------- *)

lemma inv_kme_kme_msg_sent:
  shows "invariant System.ioa (kme_kme_msg_sent nodes kmeID dec)"
  using inv_kme_kme_sent unfolding invariant_def by blast

lemma inv_kme_kme_buffer_sent:
  shows "invariant System.ioa (kme_kme_buffer_sent nodes kmeID dec)"
  using inv_kme_kme_sent unfolding invariant_def by blast

thm_oracles inv_kme_kme_sent

end

end