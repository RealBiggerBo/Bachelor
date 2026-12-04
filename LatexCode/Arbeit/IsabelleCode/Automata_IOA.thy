theory Automata_IOA
  imports Automata
begin

locale IOA =
  fixes ioa' :: "('a, 's) ioa"
  assumes is_asig_of: "is_asig_of ioa'"
      and is_starts_of: "is_starts_of ioa'"
      and is_trans_of: "is_trans_of ioa'"
      and input_enabled: "input_enabled ioa'"
begin

(*abbreviation asig where
  ‹asig ≡ asig_of ioa'›

abbreviation starts where
  ‹starts ≡ starts_of ioa'›

abbreviation trans where
  ‹trans ≡ trans_of ioa'›

abbreviation wfair where
  ‹wfair ≡ wfair_of ioa'›

abbreviation sfair where
  ‹sfair ≡ sfair_of ioa'›*)

abbreviation ioa where
  ‹ioa ≡ ioa'›

lemma is_ioa: "Automata.IOA ioa'"
  unfolding Automata.IOA_def 
  using is_asig_of is_starts_of is_trans_of input_enabled by simp

end

end