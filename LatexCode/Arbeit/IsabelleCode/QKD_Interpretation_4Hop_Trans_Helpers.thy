theory QKD_Interpretation_4Hop_Trans_Helpers
  imports QKD_Interpretation_Line_4Hop
begin

lemma trans_in_kme_no_netw:
  assumes "∀sender receiver msg. a ≠ Send sender receiver msg"
    and "∀sender receiver msg. a ≠ Receive sender receiver msg"
    and "s = (apps app1 app2 app3 app4, kmes kme1 kme2 kme3 kme4, bridges bridge1_2 bridge2_1 bridge2_3 bridge3_2 bridge3_4 bridge4_3, qkd, msgs)"
    and "t = (apps app1 app2 app3 app4, kmes kme1' kme2' kme3' kme4', bridges bridge1_2 bridge2_1 bridge2_3 bridge3_2 bridge3_4 bridge4_3, qkd, msgs)"
    and "i ∈ c_nodes"
    and kme_trans: "(kme s i, a, kme t i) ∈ trans_of (Line4Hop.kme.ioa i)"
    and "(i = Node1 ⟶ kme2 = kme2' ∧ kme3 = kme3' ∧ kme4 = kme4') ∧ 
          (i = Node2 ⟶ kme1 = kme1' ∧ kme3 = kme3' ∧ kme4 = kme4') ∧
          (i = Node3 ⟶ kme1 = kme1' ∧ kme2 = kme2' ∧ kme4 = kme4') ∧
          (i = Node4 ⟶ kme1 = kme1' ∧ kme2 = kme2' ∧ kme3 = kme3')"
  shows "(s,a,t) ∈ trans_of Line4Hop.System.ioa"
proof -
  have a_act_kme: "a ∈ act (Line4Hop.kme.ioa i)"
    using kme_trans Line4Hop.kme.is_ioa[of i] unfolding Automata.IOA_def is_trans_of_def by fastforce
  have a_in_kmes: "a ∈ act Line4Hop.kmes.ioa"
    unfolding actions_of_set_ioa using assms(5) a_act_kme by blast
  show ?thesis
  proof (rule trans_par_inductSnd)
    show "a ∉ act Line4Hop.apps.ioa" 
      unfolding actions_of_set_ioa
      using a_act_kme Line4Hop.actsDisj_app_kme assms(5) by fast
    show "a ∈ act Line4Hop.kmes_bridges_qkd_layer_network.ioa"
      apply(rule par_actL)
      using a_in_kmes .
    show "snd s ─a─Line4Hop.kmes_bridges_qkd_layer_network.ioa→ snd t"
    proof (rule trans_par_inductFst)
      show "a ∈ act Line4Hop.kmes.ioa"
        using a_in_kmes .
      show "kme s ─a─Line4Hop.kmes.ioa→ kme t"
      proof(rule trans_set_ioa_induct)
        show "i ∈ c_nodes"
          using assms(5) .
        show "a ∈ act (Line4Hop.kme.ioa i)"
          using a_act_kme .
        show "kme s i ─a─Line4Hop.kme.ioa i→ kme t i"
          using assms(6) .
        show "∀ia∈c_nodes. ia ≠ i ⟶ a ∉ act (Line4Hop.kme.ioa ia)"
          using Line4Hop.actsDisj_kme_kme assms(5) a_act_kme by blast
        show "kme t = (kme s)(i := kme t i)"
          apply(subst assms(3,4); simp add: kmes_def assms(7))+
          using assms(5) unfolding c_nodes_def by auto
      qed
      show "a ∉ act Line4Hop.bridges_qkd_layer_network.ioa"
        apply (rule no_par_act)
        unfolding actions_of_set_ioa
        using a_act_kme Line4Hop.actsDisj_kme_bridge assms(5) apply fast
        apply (rule no_par_act)
        using a_act_kme Line4Hop.actsDisj_kme_qkd assms(5) apply fast
        using assms(1,2) unfolding actions_def asig_projections asig_of_def by simp
      show "snd (snd s) = snd (snd t)"
        by(subst assms(3,4); simp)+
    qed
    show "app s = app t"
      by(subst assms(3,4); auto)+
  qed
qed

lemma trans_in_kme_netw:
  assumes "∃sender msg rcpt. a = Receive sender rcpt msg ∨ a = Send sender rcpt msg"
    and "s = (apps app1 app2 app3 app4, kmes kme1 kme2 kme3 kme4, bridges bridge1_2 bridge2_1 bridge2_3 bridge3_2 bridge3_4 bridge4_3, qkd, msgs)"
    and "t = (apps app1 app2 app3 app4, kmes kme1' kme2' kme3' kme4', bridges bridge1_2 bridge2_1 bridge2_3 bridge3_2 bridge3_4 bridge4_3, qkd, msgs')"
    and "i ∈ c_nodes"
    and kme_trans: "(kme s i, a, kme t i) ∈ trans_of (Line4Hop.kme.ioa i)"
    and netw_trans: "(network s, a, network t) ∈ trans_of (Line4Hop.network.ioa)"
    and "(i = Node1 ⟶ kme2 = kme2' ∧ kme3 = kme3' ∧ kme4 = kme4') ∧ 
          (i = Node2 ⟶ kme1 = kme1' ∧ kme3 = kme3' ∧ kme4 = kme4') ∧
          (i = Node3 ⟶ kme1 = kme1' ∧ kme2 = kme2' ∧ kme4 = kme4') ∧
          (i = Node4 ⟶ kme1 = kme1' ∧ kme2 = kme2' ∧ kme3 = kme3')"
  shows "(s,a,t) ∈ trans_of Line4Hop.System.ioa"
proof -
  have a_act_kme: "a ∈ act (Line4Hop.kme.ioa i)"
    using kme_trans Line4Hop.kme.is_ioa[of i] unfolding Automata.IOA_def is_trans_of_def by fastforce
  have a_in_kmes: "a ∈ act Line4Hop.kmes.ioa"
    unfolding actions_of_set_ioa using assms(4) a_act_kme by fast
  have a_act_netw: "a ∈ act Line4Hop.network.ioa"
    using netw_trans Line4Hop.network.is_trans_of unfolding is_trans_of_def by auto
  show ?thesis
  proof (rule trans_par_inductSnd)
    show "a ∉ act Line4Hop.apps.ioa" 
      unfolding actions_of_set_ioa
      using a_act_kme Line4Hop.actsDisj_app_kme assms(4) by fast
    show "a ∈ act Line4Hop.kmes_bridges_qkd_layer_network.ioa"
      apply(rule par_actL)
      using a_in_kmes .
    show "snd s ─a─Line4Hop.kmes_bridges_qkd_layer_network.ioa→ snd t"
    proof (rule trans_par_inductFst_Gen)
      show "a ∈ act Line4Hop.kmes.ioa"
        using a_in_kmes .
      show "kme s ─a─Line4Hop.kmes.ioa→ kme t"
      proof (rule trans_set_ioa_induct[of i])
        show "i ∈ c_nodes" 
          by (rule assms(4))
        show "a ∈ act (Line4Hop.kme.ioa i)" 
          by (rule a_act_kme)
        show "kme s i ─a─Line4Hop.kme.ioa i→ kme t i"
          using assms(5) .
        show "∀ia∈c_nodes. ia ≠ i ⟶ a ∉ act (Line4Hop.kme.ioa ia)"
          using Line4Hop.actsDisj_kme_kme assms(4) a_act_kme by blast
        show "kme t = (kme s)(i := kme t i)"
          apply(subst assms(2,3); simp add: kmes_def assms(7))+
          using assms(4) unfolding c_nodes_def by fastforce
      qed
      show "a ∈ act Line4Hop.bridges_qkd_layer_network.ioa ⟶
    snd (snd s) ─a─Line4Hop.bridges_qkd_layer_network.ioa→ snd (snd t)"
      proof (rule; rule trans_par_inductSnd)
        show "a ∉ act Line4Hop.bridges.ioa"
          unfolding actions_of_set_ioa
          using a_act_kme Line4Hop.actsDisj_kme_bridge assms(4) by fast
        show "a ∈ act Line4Hop.qkd_layer_network.ioa"
          apply(rule par_actR)
          using a_act_netw .
        show "snd (snd (snd s)) ─a─Line4Hop.qkd_layer_network.ioa→ snd (snd (snd t))"
        proof (rule trans_par_inductSnd)
          show "a ∉ act Line4Hop.qkd_layer.ioa"
            using a_act_kme Line4Hop.actsDisj_kme_qkd assms(4) by fast
          show "a ∈ act Line4Hop.network.ioa"
            using a_act_netw .
          show "network s ─a─Line4Hop.network.ioa→ network t"
            using assms(6) .
          show "qkd_layer s = qkd_layer t"
            by(subst assms(2,3); simp)+
        qed
        show "kme (snd s) = kme (snd t)"
          by(subst assms(2,3); simp)+
      qed
      show "a ∉ act Line4Hop.bridges_qkd_layer_network.ioa ⟶ snd (snd s) = snd (snd t)"
        unfolding actions_of_par using a_act_netw by fast
    qed
    show "app s = app t"
      by(subst assms(2,3); simp)+
  qed
qed

end