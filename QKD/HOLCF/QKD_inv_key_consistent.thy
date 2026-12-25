theory QKD_inv_key_consistent
  imports QKD_inv_def QKD_System_Def QKD_System_Helpers
          QKD_inv_app_key_sent
begin

context QKD_Network
begin

lemma inv_key_consistent:
  shows "invariant System.ioa (key_consistent nodes)"
proof (induction rule: invariantI)
  case (1 s)
  then show ?case
  proof (cases rule: starts_of_System)
    case (1 tn qkd net)
    then show ?thesis
      unfolding key_consistent_def by force
  qed
next
  case (2 s t a)
  show ?case
  proof (intro impI)
    assume trans:"s \<midarrow>a\<midarrow>System.ioa\<rightarrow> t"
    have "app_key_sent nodes t"
      using inv_app_key_sent reachable_n[OF 2(1) trans] unfolding invariant_def by blast
    moreover have "qkd_layer_consistent t"
      using inv_qkd_layer_consistent reachable_n[OF 2(1) trans] unfolding invariant_def by blast
    ultimately show "key_consistent nodes t"
      unfolding app_key_sent_def qkd_layer_consistent_def key_consistent_def by meson
  qed
qed

thm_oracles inv_key_consistent

thy_deps

thm_deps QKD_Network.inv_key_consistent

end

end