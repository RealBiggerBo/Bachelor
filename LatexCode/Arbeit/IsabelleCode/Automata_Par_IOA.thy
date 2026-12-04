theory Automata_Par_IOA
  imports Automata_IOA
begin

locale Par_IOA =
  A: IOA A + 
  B: IOA B
  for A :: "('a, 's) ioa"
    and B :: "('a, 't) ioa" +
  assumes compatible: "compatible A B"
begin

abbreviation par_trans where
  ‹par_trans ≡ {tr.
        let
          s = fst tr;
          a = fst (snd tr);
          t = snd (snd tr)
        in
          (a ∈ act A ∨ a ∈ act B) ∧
          (if a ∈ act A then (fst s, a, fst t) ∈ trans_of A
           else fst t = fst s) ∧
          (if a ∈ act B then (snd s, a, snd t) ∈ trans_of B
           else snd t = snd s)}›

sublocale IOA "A ∥ B"
  (*rewrites asig_eq:"asig_of ioa = asig_comp (asig_of A) (asig_of B)"
     and inp_eq:"inp ioa = (inp A ∪ inp B) - (out A ∪ out B)"
     and out_eq:"out ioa = out A ∪ out B"
     and int_eq:"int ioa = int A ∪ int B"
     and act_eq:"act ioa = act A ∪ act B"
     and starts_eq:"starts_of ioa = {p. fst p ∈ starts_of A ∧ snd p ∈ starts_of B}"
     and trans_eq:"trans_of ioa = par_trans"
     and wfair_eq:"wfair_of ioa = wfair_of A ∪ wfair_of B"
     and sfair_eq:"sfair_of ioa = sfair_of A ∪ sfair_of B"*)
  apply (unfold_locales)
proof -
  let ?ioa = "A ∥ B"
  show "is_asig_of ?ioa"
    using compatible A.is_asig_of B.is_asig_of 
    unfolding is_asig_of_def compatible_def asig_of_def is_asig_def par_def apply simp
    unfolding asig_comp_def asig_projections actions_def by auto
  show "is_starts_of ?ioa"
    using A.is_starts_of B.is_starts_of starts_of_par
    unfolding is_starts_of_def apply auto
  proof -
    fix x :: 's and xa :: 't
    assume a1: "xa ∈ starts_of B"
    assume a2: "starts_of ?ioa = {}"
    obtain bb :: "('a set × 'a set × 'a set) × 't set × ('t × 'a × 't) set × 'a set set × 'a set set ⇒ ('a set × 'a set × 'a set) × 's set × ('s × 'a × 's) set × 'a set set × 'a set set ⇒ 's × 't ⇒ bool" where
      f3: "∀X0 x1 x2. bb X0 x1 x2 = (snd x2 ∈ starts_of X0 ∧ fst x2 ∈ starts_of x1)"
      by moura
    then have "∀p pa. starts_of (pa ∥ p) = Collect (bb p pa)"
      using starts_of_par by blast
    then show False
      using f3 a2 a1 by (metis (no_types) A.is_starts_of empty_Collect_eq ex_in_conv fst_eqD is_starts_of_def snd_eqD)
  qed
  show "is_trans_of ?ioa"
    using A.is_trans_of B.is_trans_of trans_of_par by simp
  show "input_enabled ?ioa"
    using compatible A.input_enabled B.input_enabled input_enabled_par by blast
  (*show "asig_of ?ioa = asig_comp (asig_of A) (asig_of B)"
    unfolding asig_of_def par_def by simp
  show "starts_of ?ioa = {p. fst p ∈ starts_of A ∧ snd p ∈ starts_of B}"
    unfolding starts_of_def par_def by simp
  show in':"inp ?ioa = inp A ∪ inp B - (out A ∪ out B)"
    unfolding par_def asig_of_def asig_inputs_def asig_comp_def by simp
  show out':"out ?ioa = out A ∪ out B"
    unfolding par_def asig_of_def asig_outputs_def asig_comp_def by simp
  show int':"int ?ioa = int A ∪ int B"
    unfolding par_def asig_of_def asig_internals_def asig_comp_def by simp
  show "act ?ioa = act A ∪ act B"
    using in' out' int'
    unfolding actions_def par_def asig_projections asig_comp_def by auto
  show "trans_of ?ioa = par_trans"
    unfolding par_def trans_of_def by simp
  show "wfair_of ?ioa = wfair_of A ∪ wfair_of B"
    unfolding par_def wfair_of_def by simp
  show "sfair_of ?ioa = sfair_of A ∪ sfair_of B"
    unfolding par_def sfair_of_def by simp*)
qed

end

end