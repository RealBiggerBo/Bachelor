theory QKD_System_ActsDisj
  imports QKD_System_Def
begin

context QKD_Network 
begin

section NetworklessActs

lemma actsDisj_app_app:
  assumes "i ∈ nodes"
    and "j ∈ nodes"
    and "i ≠ j"
  shows "act (app.ioa i) ∩ act (app.ioa j) = {}"
  unfolding actions_def asig_projections asig_of_def
  using inj_app assms unfolding inj_on_def by (auto)

lemma actsDisj_app_kme:
  assumes "i ∈ nodes"
    and "j ∈ nodes"
  shows "act (app.ioa i) ∩ act (kme.ioa j) = {}"
  unfolding actions_def apply simp
  unfolding asig_projections asig_of_def apply simp
  using disjoint_ids unfolding disjnt_def by auto

lemma actsDisj_app_bridge:
  assumes "i ∈ nodes"
    and "j ∈ nodes"
    and "b ∈ bridgeIDs j"
  shows "act (app.ioa i) ∩ act (bridge.ioa b j) = {}"
  unfolding actions_def apply simp
  unfolding asig_projections asig_of_def apply simp
  using disjoint_ids assms unfolding disjnt_def by fast

lemma actsDisj_app_qkd:
  assumes "i ∈ nodes"
  shows "act (app.ioa i) ∩ act qkd_layer.ioa = {}"
  unfolding actions_def qkd_layer.asig apply simp
  unfolding asig_projections asig_of_def apply simp
  using disjoint_ids unfolding disjnt_def apply auto
  by fast+

lemma actsDisj_kme_kme:
  assumes "i ∈ nodes"
    and "j ∈ nodes"
    and "i ≠ j"
  shows "act (kme.ioa i) ∩ act (kme.ioa j) = {}"
  unfolding actions_def asig_projections asig_of_def
  using inj_kme assms unfolding inj_on_def by auto

lemma actsDisj_kme_bridge:
  assumes "i ∈ nodes"
    and "j ∈ nodes"
    and "b ∈ bridgeIDs j"
  shows "act (kme.ioa i) ∩ act (bridge.ioa b j) = {}"
  unfolding actions_def apply simp
  unfolding asig_projections asig_of_def apply simp
  using disjoint_ids assms unfolding disjnt_def by fast

lemma actsDisj_kme_qkd:
  assumes "i ∈ nodes"
  shows "act (kme.ioa i) ∩ act qkd_layer.ioa = {}"
  unfolding actions_def qkd_layer.asig apply simp
  unfolding asig_projections asig_of_def apply simp
  using disjoint_ids unfolding disjnt_def apply auto
  by fast+

lemma actsDisj_bridge_bridge:
  assumes "i ∈ nodes"
    and "j ∈ nodes"
    and "b1 ∈ bridgeIDs i"
    and "b2 ∈ bridgeIDs j"
    and "b1 ≠ b2"
  shows "act (bridge.ioa b1 i) ∩ act (bridge.ioa b2 j) = {}"
  unfolding actions_def asig_projections asig_of_def
  using assms by auto

lemma actsDisj_bridge_qkd:
  assumes "i ∈ nodes"
    and "b ∈ bridgeIDs i"
  shows "act (bridge.ioa b i) ∩ act qkd_layer.ioa = {}"
  unfolding actions_def qkd_layer.asig apply simp
  unfolding asig_projections asig_of_def apply simp
  using disjoint_ids unfolding disjnt_def apply auto
  by (metis IntI UNIV_I UN_I assms(2) empty_iff imageI)+


section NetworkActs

lemma acts_app_netw:
  assumes "i ∈ nodes"
  shows "act (app.ioa i) ∩ act network.ioa = {Send (appID i) rcpt msg | rcpt msg. True} ∪ {Receive sender (appID i) msg | sender msg. True}"
proof -
  let ?A = "inp (app.ioa i)"
  let ?B = "out (app.ioa i)"
  let ?C = "int (app.ioa i)"
  let ?D = "inp network.ioa"
  let ?E = "out network.ioa"
  let ?F = "int network.ioa"
  have "?C = {} ∧ ?F = {}"
    unfolding asig_projections asig_of_def by auto
  then have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = (?A ∪ ?B) ∩ (?D ∪ ?E)"
    by blast
  moreover have "... = ((?A ∪ ?B) ∩ ?D) ∪ ((?A ∪ ?B) ∩ ?E)"
    by blast
  ultimately have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = ((?A ∩ ?D) ∪ (?B ∩ ?D)) ∪ ((?A ∩ ?E) ∪ (?B ∩ ?E))"
    by blast
  moreover have "?B ∩ ?E = {}"
    unfolding asig_projections asig_of_def by auto
  moreover have "?A ∩ ?D = {}"
    unfolding asig_projections asig_of_def by auto
  ultimately have I:"(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = (?B ∩ ?D) ∪ (?A ∩ ?E)"
    by blast
  have "?B ∩ ?D = {Send (appID i) rcpt msg | rcpt msg. True}"
    unfolding asig_projections asig_of_def apply simp
    using assms(1) by blast
  moreover have "?A ∩ ?E = {Receive sender (appID i) msg | sender msg. True}"
    unfolding asig_projections asig_of_def apply simp
    using assms(1) by blast
  ultimately have II:"(?B ∩ ?D) ∪ (?A ∩ ?E) = {Send (appID i) rcpt msg | rcpt msg. True} ∪ {Receive sender (appID i) msg | sender msg. True}"
    by blast
  have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = {Send (appID i) rcpt msg | rcpt msg. True} ∪ {Receive sender (appID i) msg | sender msg. True}"
    apply(subst I)
    using II . 
  then show ?thesis
    unfolding actions_def by blast
qed

lemma acts_kme_netw:
  assumes "i ∈ nodes"
  shows "act (kme.ioa i) ∩ act network.ioa = {Send (kmeID i) rcpt msg | rcpt msg. True} ∪ {Receive sender (kmeID i) msg | sender msg. True}"
proof -
  let ?A = "inp (kme.ioa i)"
  let ?B = "out (kme.ioa i)"
  let ?C = "int (kme.ioa i)"
  let ?D = "inp network.ioa"
  let ?E = "out network.ioa"
  let ?F = "int network.ioa"
  have "?C = {} ∧ ?F = {}"
    unfolding asig_projections asig_of_def by auto
  then have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = (?A ∪ ?B) ∩ (?D ∪ ?E)"
    by blast
  moreover have "... = ((?A ∪ ?B) ∩ ?D) ∪ ((?A ∪ ?B) ∩ ?E)"
    by blast
  ultimately have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = ((?A ∩ ?D) ∪ (?B ∩ ?D)) ∪ ((?A ∩ ?E) ∪ (?B ∩ ?E))"
    by blast
  moreover have "?B ∩ ?E = {}"
    unfolding asig_projections asig_of_def by auto
  moreover have "?A ∩ ?D = {}"
    unfolding asig_projections asig_of_def by auto
  ultimately have I:"(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = (?B ∩ ?D) ∪ (?A ∩ ?E)"
    by blast
  have "?B ∩ ?D = {Send (kmeID i) rcpt msg | rcpt msg. True}"
    unfolding asig_projections asig_of_def apply simp
    using assms(1) by blast
  moreover have "?A ∩ ?E = {Receive sender (kmeID i) msg | sender msg. True}"
    unfolding asig_projections asig_of_def apply simp
    using assms(1) by blast
  ultimately have II:"(?B ∩ ?D) ∪ (?A ∩ ?E) = {Send (kmeID i) rcpt msg | rcpt msg. True} ∪ {Receive sender (kmeID i) msg | sender msg. True}"
    by blast
  have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = {Send (kmeID i) rcpt msg | rcpt msg. True} ∪ {Receive sender (kmeID i) msg | sender msg. True}"
    apply(subst I)
    using II . 
  then show ?thesis
    unfolding actions_def by blast
qed

lemma acts_bridge_netw:
  assumes "i ∈ nodes"
    and "b ∈ bridgeIDs i"
  shows "act (bridge.ioa b i) ∩ act network.ioa = {Send b rcpt msg | rcpt msg. True} ∪ {Receive sender b msg | sender msg. True}"
proof -
  let ?A = "inp (bridge.ioa b i)"
  let ?B = "out (bridge.ioa b i)"
  let ?C = "int (bridge.ioa b i)"
  let ?D = "inp network.ioa"
  let ?E = "out network.ioa"
  let ?F = "int network.ioa"
  have "?C = {} ∧ ?F = {}"
    unfolding asig_projections asig_of_def by auto
  then have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = (?A ∪ ?B) ∩ (?D ∪ ?E)"
    by blast
  moreover have "... = ((?A ∪ ?B) ∩ ?D) ∪ ((?A ∪ ?B) ∩ ?E)"
    by blast
  ultimately have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = ((?A ∩ ?D) ∪ (?B ∩ ?D)) ∪ ((?A ∩ ?E) ∪ (?B ∩ ?E))"
    by blast
  moreover have "?B ∩ ?E = {}"
    unfolding asig_projections asig_of_def by auto
  moreover have "?A ∩ ?D = {}"
    unfolding asig_projections asig_of_def by auto
  ultimately have I:"(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = (?B ∩ ?D) ∪ (?A ∩ ?E)"
    by blast
  have "?B ∩ ?D = {Send b rcpt msg | rcpt msg. True}"
    unfolding asig_projections asig_of_def apply simp
    using assms(1,2) by blast
  moreover have "?A ∩ ?E = {Receive sender b msg | sender msg. True}"
    unfolding asig_projections asig_of_def apply simp
    using assms(1,2) by blast
  ultimately have II:"(?B ∩ ?D) ∪ (?A ∩ ?E) = {Send b rcpt msg | rcpt msg. True} ∪ {Receive sender b msg | sender msg. True}"
    by blast
  have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = {Send b rcpt msg | rcpt msg. True} ∪ {Receive sender b msg | sender msg. True}"
    apply(subst I)
    using II . 
  then show ?thesis
    unfolding actions_def by blast
qed

lemma acts_qkd_netw:
  shows "act qkd_layer.ioa ∩ act network.ioa = {Send sender rcpt msg | sender rcpt msg. sender ∈ qkdID ` (⋃(bridgeIDs ` nodes))} ∪ {Receive sender rcpt msg | sender rcpt msg. rcpt ∈ qkdID ` (⋃(bridgeIDs ` nodes))}"
proof -
  let ?A = "inp (qkd_layer.ioa)"
  let ?B = "out (qkd_layer.ioa)"
  let ?C = "int (qkd_layer.ioa)"
  let ?D = "inp network.ioa"
  let ?E = "out network.ioa"
  let ?F = "int network.ioa"
  have "?C = {} ∧ ?F = {}"
    unfolding asig_projections asig_of_def qkd_layer.asig by auto
  then have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = (?A ∪ ?B) ∩ (?D ∪ ?E)"
    by blast
  moreover have "... = ((?A ∪ ?B) ∩ ?D) ∪ ((?A ∪ ?B) ∩ ?E)"
    by blast
  ultimately have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = ((?A ∩ ?D) ∪ (?B ∩ ?D)) ∪ ((?A ∩ ?E) ∪ (?B ∩ ?E))"
    by blast
  moreover have "?B ∩ ?E = {}"
    unfolding asig_projections asig_of_def qkd_layer.asig by auto
  moreover have "?A ∩ ?D = {}"
    unfolding asig_projections asig_of_def qkd_layer.asig by auto
  ultimately have I:"(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = (?B ∩ ?D) ∪ (?A ∩ ?E)"
    by blast
  have "?B ∩ ?D = {Send sender rcpt msg | sender rcpt msg. sender ∈ qkdID ` (⋃(bridgeIDs ` nodes))}"
    unfolding asig_projections asig_of_def qkd_layer.asig by auto
  moreover have "?A ∩ ?E = {Receive sender rcpt msg | sender rcpt msg. rcpt ∈ qkdID ` (⋃(bridgeIDs ` nodes))}"
    unfolding asig_projections asig_of_def qkd_layer.asig by auto
  ultimately have II:"(?B ∩ ?D) ∪ (?A ∩ ?E) = {Send sender rcpt msg | sender rcpt msg. sender ∈ qkdID ` (⋃(bridgeIDs ` nodes))} ∪ {Receive sender rcpt msg | sender rcpt msg. rcpt ∈ qkdID ` (⋃(bridgeIDs ` nodes))}"
    by metis
  have "(?A ∪ ?B ∪ ?C) ∩ (?D ∪ ?E ∪ ?F) = {Send sender rcpt msg | sender rcpt msg. sender ∈ qkdID ` (⋃(bridgeIDs ` nodes))} ∪ {Receive sender rcpt msg | sender rcpt msg. rcpt ∈ qkdID ` (⋃(bridgeIDs ` nodes))}"
    apply(subst I)
    using II . 
  then show ?thesis
    unfolding actions_def by blast
qed

lemma acts_only_netw:
  assumes "all = (appID ` nodes) ∪ (kmeID ` nodes) ∪ ⋃(bridgeIDs ` nodes) ∪ qkdID ` (⋃(bridgeIDs ` nodes))"
    and "a ∈ act System.ioa"
    and "a ∉ act apps.ioa"
    and "a ∉ act kmes.ioa"
    and "a ∉ act bridges.ioa"
    and "a ∉ act qkd_layer.ioa"
  shows "a ∈ {Send sender rcpt msg | sender rcpt msg. sender ∉ all} ∪
             {Receive sender rcpt msg | sender rcpt msg. rcpt ∉ all}"
proof -
  have step: "a ∈ act network.ioa - act apps.ioa - act kmes.ioa - act bridges.ioa - act qkd_layer.ioa"
    using assms(2-6) unfolding actions_of_par by fast
  have eq: "act network.ioa - act apps.ioa - act kmes.ioa - act bridges.ioa - act qkd_layer.ioa = 
            {Send sender rcpt msg | sender rcpt msg. sender ∉ all} ∪
            {Receive sender rcpt msg | sender rcpt msg. rcpt ∉ all}"
    using assms(1) apply simp
    unfolding actions_def asig_projections asig_of_def family qkd_layer.asig apply simp
    apply (rule set_eqI)
    apply (simp only: Un_iff Diff_iff mem_Collect_eq UN_iff image_iff)
    apply (case_tac x)
    apply (simp_all)
    by blast+
  from step eq show ?thesis by blast
qed

end

end