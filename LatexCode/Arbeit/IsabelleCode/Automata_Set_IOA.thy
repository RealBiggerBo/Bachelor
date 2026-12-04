theory Automata_Set_IOA
  imports Automata_IOA Automata_Set_Ext
begin

locale Set_IOA =
  fixes I :: "'i set"
    and g :: "'i ⇒ ('a, 's) ioa"
  assumes compatible: "pairwise_compatible I g"
      and valid_components: "⋀i. i ∈ I ⟹ Automata.IOA (g i)"
begin

sublocale IOA "set_to_ioa I g"
  (*rewrites asig_eq:"asig_of ioa = family_asig I g"
    and starts_eq:"starts_of ioa = {σ. ∀i∈I. σ i ∈ starts_of (g i)}"
    and trans_eq:"trans_of ioa = {(σ, a, τ).
      a ∈ family_actions I g ∧
      (∀i.
         if i ∈ I ∧ a ∈ actions (asig_of (g i))
         then (σ i, a, τ i) ∈ trans_of (g i)
         else τ i = σ i)}"
    and wfair_eq:"wfair_of ioa = (⋃i∈I. wfair_of (g i))"
    and sfair_eq:"sfair_of ioa = (⋃i∈I. sfair_of (g i))"*)
  apply(unfold_locales)
proof -
  show "is_asig_of (set_to_ioa I g)"
    unfolding is_asig_of_def is_asig_def asig_projections apply simp
    unfolding family_asig_def family_inputs_def family_outputs_def family_internals_def 
      asig_projections asig_of_def apply auto
    using compatible valid_components
    unfolding pairwise_compatible_def Automata.IOA_def is_asig_of_def is_asig_def asig_of_def apply auto
    unfolding compatible_def asig_projections asig_of_def actions_def apply (auto; fast)
    by (metis asig_inputs_def asig_internals_def asig_of_def comp_eq_dest_lhs compatible disjoint_iff inp_is_act
        intA_is_not_actB pairwise_compatible_def)
next
  show "is_starts_of (set_to_ioa I g)"
    unfolding is_starts_of_def apply simp
  proof -
    have "⋀i. i ∈ I ⟹ starts_of (g i) ≠ {}"
      using valid_components by (simp add: Automata.IOA_def is_starts_of_def)
    obtain σ where sigma_def: "σ = (λi. SOME s. s ∈ starts_of (g i))"
      by simp
    then have sigma_is_start: "∀i∈I. σ i ∈ starts_of (g i)"
      by (simp add: ‹⋀i. i ∈ I ⟹ starts_of (g i) ≠ {}› some_in_eq)
    then show "∃x. ∀i∈I. x i ∈ starts_of (g i)"
      by blast
  qed
next
  show "is_trans_of (set_to_ioa I g)"
    unfolding is_trans_of_def set_to_ioa_def trans_of_def by (simp add: ioa_triple_proj)
next
  show "input_enabled (set_to_ioa I g)"
    unfolding input_enabled_def
  proof (intro allI impI)
    fix a s1
    assume a_inp: "a ∈ inputs (asig_of (set_to_ioa I g))"
    let ?s2 = "λi. if i ∈ I ∧ a ∈ act (g i) then SOME s2. s1 i ─a─g i→ s2 else s1 i"
    show "∃s2. s1 ─a─(set_to_ioa I g)→ s2"
    proof (rule exI[where x = ?s2])
      have trans: "⋀i. i ∈ I ⟹ a ∈ act (g i) ⟹ (s1 i, a, ?s2 i) ∈ trans_of (g i)"
        using act_in_set_is_inp[of I g a] valid_components compatible a_inp
        unfolding Automata.IOA_def input_enabled_def
        by (auto intro: someI_ex)
      show "s1 ─a─(set_to_ioa I g)→ ?s2"
        using a_inp trans inp_is_act
        unfolding set_to_ioa_def trans_of_def apply auto
        unfolding family_actions_def family_asig_def
        unfolding family_inputs_def family_outputs_def family_internals_def apply auto
        unfolding asig_projections asig_of_def apply auto
        unfolding actions_def asig_projections by auto
    qed
  qed
  (*show "asig_of (set_to_ioa I g) = family_asig I g"
    by simp
  show "starts_of (set_to_ioa I g) = {σ. ∀i∈I. σ i ∈ starts_of (g i)} "
    by simp
  show "wfair_of (set_to_ioa I g) = (⋃i∈I. wfair_of (g i))"
    by simp
  show "sfair_of (set_to_ioa I g) = (⋃i∈I. sfair_of (g i))"
    by simp
  show "trans_of (set_to_ioa I g) = {(σ, a, τ). a ∈ family_actions I g ∧ (∀i. if i ∈ I ∧ a ∈ act (g i) then σ i ─a─g i→ τ i else τ i = σ i)}"
    by simp*)
qed

end

end