theory QKD_inv_kme_app_msg_sent
  imports QKD_inv_def QKD_System_Def QKD_System_Helpers
          QKD_inv_kme_app_buffer_sent
begin

context QKD_Network
begin

lemma kme_app_msg_sent_helper:
  assumes "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps', kmes', bridges', qkd, net')"
    and "net' = rmv_msg net sender rcpt m"
    and "can_send net sender rcpt m"
    and "kme_app_msg_sent nodes appID kmeID s"
  shows "kme_app_msg_sent nodes appID kmeID t"
  using assms unfolding kme_app_msg_sent_def apply simp apply auto
  by (smt (verit, best) UN_I imageI list.set_sel(2))

lemma inv_kme_app_msg_sent:
  shows "invariant System.ioa (kme_app_msg_sent nodes appID kmeID)"
proof (induction rule: invariantI)
  case (1 s)
  then show ?case
  proof (cases rule: starts_of_System)
    case (1 apps kmes bridges qkd net)
    then show ?thesis
      unfolding kme_app_msg_sent_def by force
  qed
next
  case (2 s t a)
  then show ?case
  proof (induction rule: System_step_induct)
    case (App_Master_RequestKey apps kmes bridges qkd net apps' net' n sae kme keys msgs)
    then show ?case
      using 2(2) by (auto simp: kme_app_msg_sent_def)
  next
    case (App_Send apps kmes bridges qkd net apps' net' n msgs rcpt msg appState)
    then have "appID n \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    then have "kme_app_msg_sent nodes appID kmeID s \<longrightarrow> kme_app_msg_sent nodes appID kmeID t"
      using App_Send(2,3,7) unfolding kme_app_msg_sent_def by simp
    then show ?case 
      using 2(2) by argo
  next
    case (Kme_Send apps kmes bridges qkd net kmes' net' n msgs rcpt msg appState)
    case (Kme_Send apps kmes bridges qkd net kmes' net' n msgs rcpt msg appState)
    note st = Kme_Send(2,3,4,6-)
    have buf: "kme_app_buffer_sent nodes appID kmeID s"
      using inv_kme_app_buffer_sent 2(1) unfolding invariant_def by fast
    have IH1: "\<forall>n1 n2 st' ms keyID keyVal.
        n1 \<in> nodes \<and> n2 \<in> nodes \<and> kme s n1 = IoaState st' ms \<and>
        (kmeID n1, appID n2, KeyResponse keyID keyVal) \<in> ms \<longrightarrow>
        qkd_has_key s keyID keyVal"
      using buf 2(2) unfolding kme_app_buffer_sent_def kme_app_msg_sent_def by blast
    have IH2: "\<forall>s1 r1 keyID keyVal.
        s1 \<in> kmeID ` nodes \<and> r1 \<in> appID ` nodes \<and> network_has_msg s s1 r1 (KeyResponse keyID keyVal) \<longrightarrow>
        qkd_has_key s keyID keyVal"
      using buf 2(2) unfolding kme_app_buffer_sent_def kme_app_msg_sent_def by blast
    have n_in: "n \<in> nodes"
      by (simp add: st)
    have kme_s: "kme s n = IoaState appState msgs"
      by (simp add: st)
    have buf_msg: "(kmeID n, rcpt, msg) \<in> msgs"
      by (simp add: st)
    have qkd_eq: "\<And>k v. qkd_has_key t k v \<longleftrightarrow> qkd_has_key s k v"
      using st by simp
    have net_new: "\<And>s1 r1 m. network_has_msg t s1 r1 m \<Longrightarrow>
        network_has_msg s s1 r1 m \<or> (s1 = kmeID n \<and> r1 = rcpt \<and> m = msg)"
      using st network_has_msg_add_msg by meson
    have new_key: "\<And>k v. msg = KeyResponse k v \<Longrightarrow> rcpt \<in> appID ` nodes \<Longrightarrow> qkd_has_key s k v"
      using IH1 n_in kme_s buf_msg imageE by blast
    show ?case
      using IH2 net_new new_key qkd_eq unfolding kme_app_msg_sent_def by metis
  next
    case (Bridge_Tick_GetKey apps kmes bridges qkds net bridges' net' n b slaveBridge otherKme qkd kme msgs)
    then show ?case
      using 2(2) by (auto simp: kme_app_msg_sent_def)
  next
    case (Bridge_Send apps kmes bridges qkds net bridges' net' n b msgs rcpt msg bridgeState)
    then have "b \<notin> kmeID ` nodes"
      using disjoint_ids unfolding disjnt_def by fast
    then have "kme_app_msg_sent nodes appID kmeID s \<longrightarrow> kme_app_msg_sent nodes appID kmeID t"
      using Bridge_Send(2,3,8) unfolding kme_app_msg_sent_def by simp
    then show ?case 
      using 2(2) by argo
  next
    case (Qkd_GetKey_Gen apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
    show ?case
      using 2(2) Qkd_GetKey_Gen(2-11)
      unfolding kme_app_msg_sent_def apply simp apply auto
       apply (metis insert_iff insert_image list.set_sel(2))
      by (metis insertI1 insert_image list.set_sel(2))
  next
    case (Qkd_GetKeyWithID_Reserve apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
    show ?case
      using 2(2) Qkd_GetKeyWithID_Reserve(2,3,8-11)
      unfolding kme_app_msg_sent_def apply simp apply auto
           apply (metis image_eqI list.set_sel(2))
          apply (metis image_eqI list.set_sel(2))
      by blast+
  next
    case (Qkd_Send apps kmes bridges qkd net qkd' net' pid gen sent rcpt keyID keyVal)
    have "\<And>keyID keyVal. qkd_has_key s keyID keyVal = qkd_has_key t keyID keyVal"
      using Qkd_Send(2,3,7,9,10) apply auto by force
    moreover have "pid \<notin> kmeID ` nodes"
      using Qkd_Send(5) disjoint_ids unfolding disjnt_def by blast
    ultimately have "kme_app_msg_sent nodes appID kmeID s \<Longrightarrow> kme_app_msg_sent nodes appID kmeID t"
      using Qkd_Send(2,3,8)
      unfolding kme_app_msg_sent_def by auto
    then show ?case
      using 2(2) by argo
  next
    case (Network_Ext_Send apps kmes bridges qkd net net' sender rcpt msg all)
    then show ?case
      using 2(2) by (auto simp: kme_app_msg_sent_def)
  qed (use 2(2) in \<open>auto simp: kme_app_msg_sent_helper\<close>)
qed

end

end