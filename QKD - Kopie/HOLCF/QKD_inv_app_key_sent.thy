theory QKD_inv_app_key_sent
  imports QKD_inv_def QKD_System_Def QKD_System_Helpers
          QKD_inv_app_kme_field_valid
          QKD_inv_kme_app_msg_sent
begin

context QKD_Network
begin

lemma inv_app_key_sent:
  shows "invariant System.ioa (app_key_sent nodes)"
proof (induction rule: invariantI)
  case (1 s)
  then show ?case
  proof (cases rule: starts_of_System)
    case (1 apps kmes bridges qkd net)
    then show ?thesis
      unfolding app_key_sent_def by force
  qed
next
  case (2 s t a)
  then show ?case
  proof(induction rule: System_step_induct)
    case (App_Master_KeyResponse apps kmes bridges qkd net apps' net' n sae kme keys msgs keyID keyVal)
    then have "kme \<in> kmeID ` nodes"
      using inv_app_kme_field_valid 2(1) unfolding app_kme_field_valid_def invariant_def by fastforce
    moreover have "kme_app_msg_sent nodes appID kmeID s"
      using inv_kme_app_msg_sent 2(1) unfolding invariant_def by fast
    moreover have "network_has_msg s kme (appID n) (KeyResponse keyID keyVal)"
      using App_Master_KeyResponse(2,8) by (metis hd_in_set snd_eqD)
    ultimately have "qkd_has_key s keyID keyVal"
      using App_Master_KeyResponse(4)
      unfolding kme_app_msg_sent_def by blast
    then show ?case
      using 2(2) App_Master_KeyResponse(2,3,4,6-) unfolding app_key_sent_def by auto
  next
    case (App_Slave_KeyResponse apps kmes bridges qkd net apps' net' n sae kme keys msgs keyID keyVal)
    then have "kme \<in> kmeID ` nodes"
      using inv_app_kme_field_valid 2(1) unfolding app_kme_field_valid_def invariant_def by fastforce
    moreover have "kme_app_msg_sent nodes appID kmeID s"
      using inv_kme_app_msg_sent 2(1) unfolding invariant_def by fast
    moreover have "network_has_msg s kme (appID n) (KeyResponse keyID keyVal)"
      using App_Slave_KeyResponse(2,8) by (metis hd_in_set snd_eqD)
    ultimately have "qkd_has_key s keyID keyVal"
      using App_Slave_KeyResponse(4)
      unfolding kme_app_msg_sent_def by blast
    then show ?case
      using 2(2) App_Slave_KeyResponse(2,3,4,6-) unfolding app_key_sent_def by auto
  next
    case (Qkd_GetKeyWithID_Reserve apps kmes bridges qkd net qkd' net' pid gen sent sender target keyID keyVal)
    then have "\<And>keyID keyVal. qkd_has_key s keyID keyVal \<Longrightarrow> qkd_has_key s keyID keyVal"
      by blast
    then have "app_key_sent nodes s \<Longrightarrow> app_key_sent nodes t"
      using 2(2) Qkd_GetKeyWithID_Reserve(2,3,10,11) unfolding app_key_sent_def by fastforce
    then show ?case
      using 2(2) by auto
  next
    case (Qkd_Send apps kmes bridges qkd net qkd' net' pid gen sent rcpt keyID keyVal)
    then have "\<And>keyID keyVal. qkd_has_key s keyID keyVal \<Longrightarrow> qkd_has_key s keyID keyVal"
      by blast
    then have "app_key_sent nodes s \<Longrightarrow> app_key_sent nodes t"
      using 2(2) Qkd_Send(2,3,9,10) unfolding app_key_sent_def by fastforce
    then show ?case
      using 2(2) by auto
  qed(use 2(2) in \<open>auto simp: app_key_sent_def\<close>)
qed

end

end