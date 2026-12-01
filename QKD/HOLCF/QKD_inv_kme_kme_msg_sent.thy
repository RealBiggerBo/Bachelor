theory QKD_inv_kme_kme_msg_sent
  imports QKD_inv_def QKD_System_Def QKD_System_Helpers
          QKD_inv_kme_msg_KMKeyResponse_field_valid
          QKD_inv_kme_kme_buffer_sent
begin

context QKD_Network
begin

(*lemma kme_kme_msg_sent_helper_receive:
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

lemma inv_kme_kme_msg_sent:
  shows "invariant System.ioa (kme_kme_msg_sent nodes kmeID dec)"
proof (induction rule: invariantI)
  case (1 s)
  then show ?case
  proof (cases rule: starts_of_System)
    case (1 apps kmes bridges qkd net)
    then show ?thesis
      unfolding kme_kme_msg_sent_def by force
  qed
next
  case (2 s t a)
  then show ?case
  proof (induction rule: System_step_induct)
    case (App_Master_RequestKey apps kmes bridges qkd net apps' net' n sae kme keys msgs)
    then show ?case
      using 2(2) by (auto simp: kme_kme_msg_sent_def)
  next
    case (App_Send apps kmes bridges qkd net apps' net' n msgs rcpt msg appState)
    have "appID n \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    then show ?case
      using 2(2) App_Send by (auto simp: kme_kme_msg_sent_helper_send)
  next
    case (Kme_Send apps kmes bridges qkd net kmes' net' n msgs rcpt msg appState)
    have buf: "kme_kme_buffer_sent nodes kmeID dec s"
      sorry
    have tt: "t = (apps, kmes', bridges, qkd, add_msg net (kmeID n) rcpt msg)"
      using Kme_Send by simp
    have qk: "\<And>k v. qkd_has_key t k v \<longleftrightarrow> qkd_has_key s k v"
      using Kme_Send by simp
    show ?case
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
          using 2(2) asm key_s unfolding kme_kme_msg_sent_def by meson
        then show ?thesis using qk by simp
      next
        (* message is the one we just sent: it came from our buffer *)
        assume new: "s1 = kmeID n \<and> r1 = rcpt \<and> KMKeyResponse encKeyID keyID keyVal' = msg"
        from asm obtain n2 where n2: "n2 \<in> nodes" "r1 = kmeID n2" by auto
        have "qkd_has_key s keyID (dec keyVal' encKeyVal)"
          using buf Kme_Send new n2 key_s
          unfolding kme_kme_buffer_sent_def by force
        then show ?thesis using qk by simp
      qed
    qed
  next
    case (Bridge_Tick_GetKey apps kmes bridges qkds net bridges' net' n b slaveBridge otherKme qkd kme msgs)
    then show ?case
      using 2(2) by (auto simp: kme_kme_msg_sent_def)
  next
    case (Bridge_Send apps kmes bridges qkds net bridges' net' n b msgs rcpt msg bridgeState)
    then have "b \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    then show ?case
      using 2(2) Bridge_Send by (auto simp: kme_kme_msg_sent_helper_send)
  next
    case (Qkd_GetKey_Gen apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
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
    ultimately show ?case
      using kme_kme_msg_sent_helper_qkd[OF Qkd_GetKey_Gen(2,3)] 2(2) by blast
  next
    case (Qkd_GetKeyWithID_Reserve apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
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
    ultimately show ?case
      using kme_kme_msg_sent_helper_qkd[OF Qkd_GetKeyWithID_Reserve(2,3)] 2(2) by blast
  next
    case (Qkd_Send apps kmes bridges qkd net qkd' net' pid gen sent rcpt keyID keyVal)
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
    ultimately show ?case
      using kme_kme_msg_sent_helper_qkd[OF Qkd_Send(2,3)] 2(2) by blast
  next
    case (Network_Ext_Send apps kmes bridges qkd net net' sender rcpt msg all)
    then show ?case
      using 2(2) by (auto simp: kme_kme_msg_sent_def)
  qed
    (use 2(2) in \<open>auto simp: kme_kme_msg_sent_helper_receive\<close>)
qed*)

end

end