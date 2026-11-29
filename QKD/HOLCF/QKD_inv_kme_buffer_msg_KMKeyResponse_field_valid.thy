theory QKD_inv_kme_buffer_msg_KMKeyResponse_field_valid
  imports QKD_inv_def QKD_System_Def QKD_System_Helpers
          QKD_inv_kme_store_key_sent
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

lemma kme_buffer_msg_KMKeyResponse_field_valid_helper_kme:
  assumes "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps, kmes', bridges, qkd, net')"
    and "kmes n = IoaState state msgs"
    and "kmes' = kmes(n := IoaState state' (msgs \<union> newMsgs))"
    and "net' = rmv_msg net sender (kmeID n) msg"
    and "can_send net sender (kmeID n) msg"
    and "\<And>rcpt encKeyID keyID keyVal. (kmeID n, rcpt, KMKeyResponse encKeyID keyID keyVal) \<in> newMsgs \<Longrightarrow> (\<exists>encKeyVal. kme_has_key (kme s n) encKeyID encKeyVal)"
    and "kme_store_key_sent nodes kmeID s"
    and "kme_buffer_msg_KMKeyResponse_field_valid nodes kmeID s"
  shows "kme_buffer_msg_KMKeyResponse_field_valid nodes kmeID t"
  unfolding kme_buffer_msg_KMKeyResponse_field_valid_def
proof (intro allI impI)
  fix n2 rcpt st2 ms2 encKeyID keyID keyVal'
  assume a: "n2 \<in> nodes \<and> kme t n2 = IoaState st2 ms2 \<and>
             (kmeID n2, rcpt, KMKeyResponse encKeyID keyID keyVal') \<in> ms2"
  (* old invariant and store invariant in unfolded form *)
  have inv: "\<forall>n rcpt state msgs encKeyID keyID keyVal'.
               n \<in> nodes \<and> kme s n = IoaState state msgs \<and>
               (kmeID n, rcpt, KMKeyResponse encKeyID keyID keyVal') \<in> msgs
               \<longrightarrow> (\<exists>encKeyVal. qkd_has_key s encKeyID encKeyVal)"
    using assms(9) unfolding kme_buffer_msg_KMKeyResponse_field_valid_def .
  have store: "\<forall>n keyID keyVal. n \<in> nodes \<and> kme_has_key (kme s n) keyID keyVal
               \<longrightarrow> qkd_has_key s keyID keyVal"
    using assms(8) unfolding kme_store_key_sent_def .
  (* the QKD layer does not change *)
  have transfer: "\<And>k v. qkd_has_key s k v \<Longrightarrow> qkd_has_key t k v"
    by (simp add: assms(1,2))
  (* the KME after the step *)
  have kt: "kme t n2 = (kmes(n := IoaState state' (msgs \<union> newMsgs))) n2"
    using assms(2,4) by simp
  have ks: "kme s n = IoaState state msgs"
    using assms(1,3) by simp
  have goal_s: "\<exists>encKeyVal. qkd_has_key s encKeyID encKeyVal"
  proof (cases "n2 = n")
    case True
    have n_in: "n \<in> nodes" using a True by simp
    have eq: "IoaState st2 ms2 = IoaState state' (msgs \<union> newMsgs)"
      using a kt True by simp
    have ms: "ms2 = msgs \<union> newMsgs" using eq by simp
    have mem: "(kmeID n, rcpt, KMKeyResponse encKeyID keyID keyVal') \<in> ms2"
      using a True by simp
    from mem ms
    have cases: "(kmeID n, rcpt, KMKeyResponse encKeyID keyID keyVal') \<in> msgs \<or>
                 (kmeID n, rcpt, KMKeyResponse encKeyID keyID keyVal') \<in> newMsgs"
      by simp
    then show ?thesis
    proof
      assume old: "(kmeID n, rcpt, KMKeyResponse encKeyID keyID keyVal') \<in> msgs"
      have c: "n \<in> nodes \<and> kme s n = IoaState state msgs \<and>
               (kmeID n, rcpt, KMKeyResponse encKeyID keyID keyVal') \<in> msgs"
        using n_in ks old by simp
      from inv c show ?thesis by blast
    next
      assume new: "(kmeID n, rcpt, KMKeyResponse encKeyID keyID keyVal') \<in> newMsgs"
      from assms(7)[OF new] obtain v where v: "kme_has_key (kme s n) encKeyID v" by blast
      from store n_in v have "qkd_has_key s encKeyID v" by blast
      then show ?thesis by blast
    qed
  next
    case False
    have kt2: "kme t n2 = kmes n2" using kt False by simp
    have ks2: "kme s n2 = kmes n2" using assms(1) by simp
    have c: "n2 \<in> nodes \<and> kme s n2 = IoaState st2 ms2 \<and>
             (kmeID n2, rcpt, KMKeyResponse encKeyID keyID keyVal') \<in> ms2"
      using a kt2 ks2 by simp
    from inv c show ?thesis by blast
  qed
  then obtain v where "qkd_has_key s encKeyID v" by blast
  then have "qkd_has_key t encKeyID v" by (rule transfer)
  then show "\<exists>encKeyVal. qkd_has_key t encKeyID encKeyVal" by blast
qed

lemma inv_kme_buffer_msg_KMKeyResponse_field_valid:
  shows "invariant System.ioa (kme_buffer_msg_KMKeyResponse_field_valid nodes kmeID)"
proof (induction rule: invariantI)
  case (1 s)
  then show ?case
  proof (cases rule: starts_of_System)
    case (1 apps kmes bridges qkd net)
    then show ?thesis
      unfolding kme_buffer_msg_KMKeyResponse_field_valid_def by force
  qed
next
  case (2 s t a)
  then show ?case
  proof (induction rule: System_step_induct)
    case (Kme_KMGetKeyWithID_IDFound apps kmes bridges qkd net kmes' net' n masterSae keyID keyID2 slaveSae store route saeToKme bridgeIDs kmeIDs msgs sender val val2)
    have "kme_store_key_sent nodes kmeID s"
      using inv_kme_store_key_sent 2(1) unfolding invariant_def by fast
    then show ?case
      using kme_buffer_msg_KMKeyResponse_field_valid_helper_kme[OF Kme_KMGetKeyWithID_IDFound(2,3,11,12,7,8)] 
       Kme_KMGetKeyWithID_IDFound(2,10,11) 2(2) by auto
  next
    case (Kme_KMGetKeyWithID_IDNotFound_Return apps kmes bridges qkd net kmes' net' n nextKme prevKme keyID keyVal' store keyID2 val2 keyID3 val3 masterSae route saeToKme bridgeIDs kmeIDs msgs slaveSae)
    have "kme_store_key_sent nodes kmeID s"
      using inv_kme_store_key_sent 2(1) unfolding invariant_def by fast
    then show ?case
      using kme_buffer_msg_KMKeyResponse_field_valid_helper_kme[OF Kme_KMGetKeyWithID_IDNotFound_Return(2,3,11,12,7,8)] 
       Kme_KMGetKeyWithID_IDNotFound_Return(2,9,11) 2(2) by auto
  next
    case (Kme_Send apps kmes bridges qkd net kmes' net' n msgs rcpt msg appState)
    then show ?case
      using 2(2) by(auto simp: kme_buffer_msg_KMKeyResponse_field_valid_def)
  next
    case (Qkd_GetKey_Gen apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
    then show ?case
      using 2(2) by(auto simp: kme_buffer_msg_KMKeyResponse_field_valid_def)
  next
    case (Qkd_GetKeyWithID_Reserve apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
    then show ?case
      using 2(2) by(auto simp: kme_buffer_msg_KMKeyResponse_field_valid_def)
  next
    case (Qkd_Send apps kmes bridges qkd net qkd' net' pid gen sent rcpt keyID keyVal)
    then show ?case
      using 2(2) by(auto simp: kme_buffer_msg_KMKeyResponse_field_valid_def)
  qed
    (use 2(2) in \<open>auto simp: kme_buffer_msg_KMKeyResponse_field_valid_def\<close>)
qed

end

end