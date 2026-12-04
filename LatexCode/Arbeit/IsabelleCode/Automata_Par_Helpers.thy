theory Automata_Par_Helpers
  imports Automata
begin

section ‹Par\_Commute›

lemma Par_Asig_Commute:
  shows "asig_of (a ∥ b) = asig_of (b ∥ a)"
  by (simp add: Un_commute asig_comp_def asig_of_par)

lemma Par_Starts_Commute:
  assumes "f = (λ(a,b). (b,a))"
  shows "starts_of (a ∥ b) = {f x | x. x ∈ starts_of (b ∥ a)}"
  unfolding starts_of_def par_def apply simp
  using assms by fastforce

lemma Par_Trans_Commute:
  assumes "f = (λ((a,b),c,(d,e)). ((b,a),c,(e,d)))"
  shows "trans_of (a ∥ b) = {f x | x. x ∈ trans_of (b ∥ a)}"
  unfolding trans_of_def par_def apply simp
  using assms apply auto
  by blast+

lemma Par_Wfair_Commute:
  shows "wfair_of (a ∥ b) = wfair_of (b ∥ a)"
  by (simp add: Un_commute wfair_of_def par_def)

lemma Par_Sfair_Commute:
  shows "sfair_of (a ∥ b) = sfair_of (b ∥ a)"
  by (simp add: Un_commute sfair_of_def par_def)


section ‹Par\_Assoc›

lemma Par_Asig_Assoc:
  shows "asig_of ((a ∥ b) ∥ c) = asig_of (a ∥ (b ∥ c))"
  unfolding asig_of_def par_def apply simp
  unfolding asig_comp_def apply auto
  by (simp add: asig_triple_proj)+

lemma Par_Starts_Assoc:
  assumes "f = (λ(a,(b,c)). ((a,b),c))"
  shows "starts_of ((a ∥ b) ∥ c) = {f x | x. x ∈ starts_of (a ∥ (b ∥ c))}"
  unfolding starts_of_def par_def apply simp
  using assms by fastforce

lemma Par_Trans_Assoc:
  assumes "f = (λ((a,(b,c)),d,(e,(f,g))). (((a,b),c),d,((e,f),g)))"
  shows "trans_of ((a ∥ b) ∥ c) = {f x | x. x ∈ trans_of (a ∥ (b ∥ c))}"
  unfolding assms
  by (force simp add: trans_of_par actions_of_par Let_def prod_eq_iff)

lemma Par_Wfair_Assoc:
  shows "wfair_of ((a ∥ b) ∥ c) = wfair_of (a ∥ (b ∥ c))"
  by (simp add: Un_commute wfair_of_def par_def; blast)

lemma Par_Sfair_Assoc:
  shows "sfair_of ((a ∥ b) ∥ c) = sfair_of (a ∥ (b ∥ c))"
  by (simp add: Un_commute sfair_of_def par_def; blast)

section ProofTactics

lemma compatibleParR:
  shows "compatible A (B ∥ C) ⟷ compatible A B ∧ compatible A C"
  unfolding compatible_def outputs_of_par internals_of_par actions_of_par by auto

lemma compatibleParL:
  shows "compatible (A ∥ B) C ⟷ compatible A C ∧ compatible B C"
  unfolding compatible_def outputs_of_par internals_of_par actions_of_par by auto

lemma starts_of_par_split[case_names "startsA" "startsB"]:
  assumes startsA: "starts_of A = {a}"
  assumes startsB: "starts_of B = {b}"
  shows "starts_of (A ∥ B) = {(a,b)}"
  unfolding starts_of_par
  using assms by fastforce

lemma trans_par_inductL:
  assumes "a ∈ act A"
    and "(s1, a, t1) ∈ trans_of A"
    and "a ∉ act B"
  shows "((s1,s2),a,(t1,s2)) ∈ trans_of (A ∥ B)"
  apply(subst trans_of_par)
  using assms by force

lemma trans_par_inductFst:
  assumes "a ∈ act A"
    and "(fst s, a, fst t) ∈ trans_of A"
    and "a ∉ act B"
    and "snd s = snd t"
  shows "(s,a,t) ∈ trans_of (A ∥ B)"
  apply(subst trans_of_par)
  using assms by simp

lemma trans_par_inductFst_Gen:
  assumes "a ∈ act A"
    and "(fst s, a, fst t) ∈ trans_of A"
    and "a ∈ act B ⟶ snd s ─a─B→ snd t"
    and "a ∉ act B ⟶ snd s = snd t"
  shows "(s,a,t) ∈ trans_of (A ∥ B)"
  apply(subst trans_of_par)
  using assms by simp

lemma trans_par_inductR:
  assumes "a ∉ act A"
    and "a ∈ act B"
    and "(s2, a, t2) ∈ trans_of B"
  shows "((s1,s2),a,(s1,t2)) ∈ trans_of (A ∥ B)"
  apply(subst trans_of_par)
  using assms by force

lemma trans_par_inductSnd:
  assumes "a ∉ act A"
    and "a ∈ act B"
    and "(snd s, a, snd t) ∈ trans_of B"
    and "fst s = fst t"
  shows "(s, a, t) ∈ trans_of (A ∥ B)"
  apply(subst trans_of_par)
  using assms by simp

lemma trans_par_inductSnd_Gen:
  assumes "a ∉ act A ⟶ fst s = fst t"
    and "a ∈ act A ⟶ fst s ─a─A→ fst t"
    and "a ∈ act B"
    and "(snd s, a, snd t) ∈ trans_of B"
  shows "(s,a,t) ∈ trans_of (A ∥ B)"
  apply(subst trans_of_par)
  using assms by simp

lemma no_par_act:
  assumes "a ∉ act A"
    and "a ∉ act B"
  shows "a ∉ act (A ∥ B)"
  unfolding actions_of_par
  using assms by simp

lemma par_actL:
  assumes "a ∈ act A"
  shows "a ∈ act (A ∥ B)"
  unfolding actions_of_par
  using assms by simp

lemma par_actR:
  assumes "a ∈ act B"
  shows "a ∈ act (A ∥ B)"
  unfolding actions_of_par
  using assms by simp

lemma par_trans_elim:
  assumes "s ─a─(A ∥ B)→ t"
  shows "(a ∈ act A ⟶ fst s ─a─A→ fst t) ∧
         (a ∉ act A ⟶ fst s = fst t) ∧
         (a ∈ act B ⟶ snd s ─a─B→ snd t) ∧
         (a ∉ act B ⟶ snd s = snd t)"
  using assms unfolding trans_of_par by simp

end