theory QKD_inv_kme_msg_KMKeyResponse_field_valid
  imports QKD_inv_def QKD_System_Def QKD_System_Helpers
begin

context QKD_Network
begin

lemma kme_msg_KMKeyResponse_field_valid_helper_receive:
  assumes "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps', kmes', bridges', qkd, net')"
    and "net' = rmv_msg net sender rcpt msg"
    and "can_send net sender rcpt msg"
    and "kme_msg_KMKeyResponse_field_valid nodes kmeID s"
  shows "kme_msg_KMKeyResponse_field_valid nodes kmeID t"
  unfolding kme_msg_KMKeyResponse_field_valid_def
proof(intro allI impI)
  fix s1 r1 encKeyID keyID keyVal'
  assume assm:"s1 \<in> kmeID ` nodes \<and>
          r1 \<in> kmeID ` nodes \<and>
          network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
  then have "network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
    using assms(1-4) apply(auto split: if_splits)
    using image_eqI list.set_sel(2) by fast+
  then have "\<exists>encKeyVal. qkd_has_key s encKeyID encKeyVal"
    using assm assms(5) unfolding kme_msg_KMKeyResponse_field_valid_def by meson
  then show "\<exists>encKeyVal. qkd_has_key t encKeyID encKeyVal"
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

lemma kme_kme_msg_sent_helper_qkd:
  assumes "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps, kmes, bridges, qkd', net')"
    and net_old: "\<And>s1 r1 encKeyID keyID keyVal'.
          network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal') \<Longrightarrow>
          network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
    and qkd_mono: "\<And>k v. qkd_has_key s k v \<Longrightarrow> qkd_has_key t k v"
    and qkd_back: "\<And>s1 r1 encKeyID keyID keyVal' encKeyVal.
          network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal') \<Longrightarrow>
          qkd_has_key t encKeyID encKeyVal \<Longrightarrow>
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

lemma inv_kme_msg_KMKeyResponse_field_valid:
  shows "invariant System.ioa (kme_msg_KMKeyResponse_field_valid nodes kmeID)"
proof (induction rule: invariantI)
  case (1 s)
  then show ?case
  proof (cases rule: starts_of_System)
    case (1 apps kmes bridges qkd net)
    then show ?thesis
      unfolding kme_msg_KMKeyResponse_field_valid_def by force
  qed
next
  case (2 s t a)
  then show ?case
  proof (induction rule: System_step_induct)
    case (App_Master_RequestKey apps kmes bridges qkd net apps' net' n sae kme keys msgs)
    then show ?case
      using 2(2) by (auto simp: kme_msg_KMKeyResponse_field_valid_def)
  next
    case (App_Send apps kmes bridges qkd net apps' net' n msgs rcpt msg appState)
    have "appID n \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    then show ?case
      using 2(2) App_Send by (auto simp: kme_msg_KMKeyResponse_field_valid_def)
  next
    case (Kme_Send apps kmes bridges qkd net kmes' net' n msgs rcpt msg appState)
    then show ?case
      using 2(2) sorry
  next
    case (Bridge_Tick_GetKey apps kmes bridges qkds net bridges' net' n b slaveBridge otherKme qkd kme msgs)
    then show ?case
      using 2(2) by (auto simp: kme_msg_KMKeyResponse_field_valid_def)
  next
    case (Bridge_Send apps kmes bridges qkds net bridges' net' n b msgs rcpt msg bridgeState)
    then have "b \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    then show ?case
      using 2(2) Bridge_Send by (auto simp: kme_msg_KMKeyResponse_field_valid_def)
  next
    case (Qkd_GetKey_Gen apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
    then have "pid \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    moreover have "\<And>s1 r1 encKeyID keyID keyVal'. \<lbrakk>s1 \<in> kmeID ` nodes; r1 \<in> kmeID ` nodes; network_has_msg t s1 r1 (KMKeyResponse encKeyID keyID keyVal')\<rbrakk> \<Longrightarrow> network_has_msg s s1 r1 (KMKeyResponse encKeyID keyID keyVal')"
      using calculation Qkd_GetKey_Gen(2,3,7,8,9,10,11) by (simp split: if_splits)
    ultimately have "kme_msg_KMKeyResponse_field_valid nodes kmeID s \<Longrightarrow> kme_msg_KMKeyResponse_field_valid nodes kmeID t"
      using Qkd_GetKey_Gen(2,3,10,11) unfolding kme_msg_KMKeyResponse_field_valid_def by (auto; metis imageI)
    then show ?case
      using 2(2) by blast
  next
    case (Qkd_GetKeyWithID_Reserve apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
    then have "pid \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    moreover have "\<And>keyID keyVal. qkd_has_key s keyID keyVal = qkd_has_key t keyID keyVal"
      using Qkd_GetKeyWithID_Reserve(2,3,7,10,11) by force
    ultimately show ?case
      using 2(2) Qkd_GetKeyWithID_Reserve by (auto simp: kme_msg_KMKeyResponse_field_valid_def)
  next
    case (Qkd_Send apps kmes bridges qkd net qkd' net' pid gen sent rcpt keyID keyVal)
    then have "pid \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    moreover have "\<And>keyID keyVal. qkd_has_key s keyID keyVal = qkd_has_key t keyID keyVal"
      using Qkd_Send(2,3,7,9,10) by force
    ultimately show ?case
      using 2(2) Qkd_Send by (auto simp: kme_msg_KMKeyResponse_field_valid_def)
  next
    case (Network_Ext_Send apps kmes bridges qkd net net' sender rcpt msg all)
    then show ?case
      using 2(2) by (auto simp: kme_msg_KMKeyResponse_field_valid_def)
  qed
    (use 2(2) in \<open>auto simp: kme_msg_KMKeyResponse_field_valid_helper_receive\<close>)
qed

end

end