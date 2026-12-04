theory QKD_System_Helpers_Trans_Elim
  imports QKD_System_Def
begin

context QKD_Network
begin

lemma System_trans_elim [elim]:
  assumes "s ─a─System.ioa→ t"
      and "s = (apps, kmes, bridges, qkd, net)"
      and "t = (apps', kmes', bridges', qkd', net')"
  shows "(a ∈ act apps.ioa ⟶ apps ─a─apps.ioa→ apps') ∧
         (a ∉ act apps.ioa ⟶ apps = apps') ∧
         (a ∈ act kmes.ioa ⟶ kmes ─a─kmes.ioa→ kmes') ∧
         (a ∉ act kmes.ioa ⟶ kmes = kmes') ∧
         (a ∈ act bridges.ioa ⟶ bridges ─a─bridges.ioa→ bridges') ∧
         (a ∉ act bridges.ioa ⟶ bridges = bridges') ∧
         (a ∈ act qkd_layer.ioa ⟶ qkd ─a─qkd_layer.ioa→ qkd') ∧
         (a ∉ act qkd_layer.ioa ⟶ qkd = qkd') ∧
         (a ∈ act network.ioa ⟶ net ─a─network.ioa→ net') ∧
         (a ∉ act network.ioa ⟶ net = net')"
proof -
  let ?a = "a ∈ act apps.ioa ⟶ apps ─a─apps.ioa→ apps'"
  let ?b = "a ∉ act apps.ioa ⟶ apps = apps'"
  let ?c = "a ∈ act kmes_bridges_qkd_layer_network.ioa ⟶ (kmes, bridges, qkd, net) ─a─kmes_bridges_qkd_layer_network.ioa→ (kmes', bridges', qkd', net')"
  let ?d = "a ∉ act kmes_bridges_qkd_layer_network.ioa ⟶ (kmes, bridges, qkd, net) = (kmes', bridges', qkd', net')"
  have ABCD:"?a ∧ ?b ∧ ?c ∧ ?d"
    using assms(1) par_trans_elim[of s a t apps.ioa kmes_bridges_qkd_layer_network.ioa]
    by (simp only: assms(2,3) snd_conv fst_conv; fastforce)
  moreover have "(a ∈ act kmes.ioa ⟶ kmes ─a─kmes.ioa→ kmes') ∧
         (a ∉ act kmes.ioa ⟶ kmes = kmes') ∧
         (a ∈ act bridges.ioa ⟶ bridges ─a─bridges.ioa→ bridges') ∧
         (a ∉ act bridges.ioa ⟶ bridges = bridges') ∧
         (a ∈ act qkd_layer.ioa ⟶ qkd ─a─qkd_layer.ioa→ qkd') ∧
         (a ∉ act qkd_layer.ioa ⟶ qkd = qkd') ∧
         (a ∈ act network.ioa ⟶ net ─a─network.ioa→ net') ∧
         (a ∉ act network.ioa ⟶ net = net')"
  proof (cases "a ∈ act kmes_bridges_qkd_layer_network.ioa")
    case True
    let ?a = "a ∈ act kmes.ioa ⟶ kmes ─a─kmes.ioa→ kmes'"
    let ?b = "a ∉ act kmes.ioa ⟶ kmes = kmes'"
    let ?c = "a ∈ act bridges_qkd_layer_network.ioa ⟶ (bridges, qkd, net) ─a─bridges_qkd_layer_network.ioa→ (bridges', qkd', net')"
    let ?d = "a ∉ act bridges_qkd_layer_network.ioa ⟶ (bridges, qkd, net) = (bridges', qkd', net')"
    have trans:"(kmes, bridges, qkd, net) ─a─kmes_bridges_qkd_layer_network.ioa→ (kmes', bridges', qkd', net')"
      using True ABCD by fast
    have ABCD':"?a ∧ ?b ∧ ?c ∧ ?d"
      using par_trans_elim[OF trans] 
      by (simp only: fst_conv snd_conv)
    moreover have "(a ∈ act bridges.ioa ⟶ bridges ─a─bridges.ioa→ bridges') ∧
                   (a ∉ act bridges.ioa ⟶ bridges = bridges') ∧
                   (a ∈ act qkd_layer.ioa ⟶ qkd ─a─qkd_layer.ioa→ qkd') ∧
                   (a ∉ act qkd_layer.ioa ⟶ qkd = qkd') ∧
                   (a ∈ act network.ioa ⟶ net ─a─network.ioa→ net') ∧
                   (a ∉ act network.ioa ⟶ net = net')"
    proof (cases "a ∈ act bridges_qkd_layer_network.ioa")
      case True
      let ?a = "a ∈ act bridges.ioa ⟶ bridges ─a─bridges.ioa→ bridges'"
      let ?b = "a ∉ act bridges.ioa ⟶ bridges = bridges'"
      let ?c = "a ∈ act qkd_layer_network.ioa ⟶ (qkd, net) ─a─qkd_layer_network.ioa→ (qkd', net')"
      let ?d = "a ∉ act qkd_layer_network.ioa ⟶ (qkd, net) = (qkd', net')"
      have trans':"(bridges, qkd, net) ─a─bridges_qkd_layer_network.ioa→ (bridges', qkd', net')"
        using True ABCD' by fastforce
      have ABCD'':"?a ∧ ?b ∧ ?c ∧ ?d"
        using par_trans_elim[OF trans']
        by (simp only: fst_conv snd_conv)
      moreover have "(a ∈ act qkd_layer.ioa ⟶ qkd ─a─qkd_layer.ioa→ qkd') ∧
                     (a ∉ act qkd_layer.ioa ⟶ qkd = qkd') ∧
                     (a ∈ act network.ioa ⟶ net ─a─network.ioa→ net') ∧
                     (a ∉ act network.ioa ⟶ net = net')"
      proof (cases "a ∈ act qkd_layer_network.ioa")
        case True
        let ?a = "a ∈ act qkd_layer.ioa ⟶ qkd ─a─qkd_layer.ioa→ qkd'"
        let ?b = "a ∉ act qkd_layer.ioa ⟶ qkd = qkd'"
        let ?c = "a ∈ act network.ioa ⟶ net ─a─network.ioa→ net'"
        let ?d = "a ∉ act network.ioa ⟶ net = net'"
        have trans'':"(qkd, net) ─a─qkd_layer_network.ioa→ (qkd', net')"
          using True ABCD'' by fastforce
        have "?a ∧ ?b ∧ ?c ∧ ?d"
          using par_trans_elim[OF trans'']
          by (simp only: fst_conv snd_conv)
        then show ?thesis
          by meson
      next
        case False
        then have "a ∉ act qkd_layer.ioa ∧ a ∉ act network.ioa"
          unfolding actions_of_par by fastforce
        then show ?thesis
          using ABCD'' False by fastforce
      qed
      ultimately show ?thesis 
        by force
    next
      case False
      then have "a ∉ act bridges.ioa ∧ a ∉ act qkd_layer.ioa ∧ a ∉ act network.ioa"
        unfolding actions_of_par by fastforce
      then show ?thesis
        using ABCD' False by fastforce
    qed
    ultimately show ?thesis
      by force
  next
    case False
    then have "a ∉ act kmes.ioa ∧ a ∉ act bridges.ioa ∧ a ∉ act qkd_layer.ioa ∧ a ∉ act network.ioa"
      unfolding actions_of_par by fastforce
    then show ?thesis
      using ABCD False by fastforce
  qed
  ultimately show ?thesis 
    by blast
qed

lemma System_trans_act_elim [elim]:
  assumes "s ─a─System.ioa→ t"
  shows "a ∈ act apps.ioa ∨ a ∈ act kmes.ioa ∨ a ∈ act bridges.ioa ∨ a ∈ act qkd_layer.ioa ∨ a ∈ act network.ioa"
  using assms
  unfolding trans_of_par actions_of_par by simp

end

end