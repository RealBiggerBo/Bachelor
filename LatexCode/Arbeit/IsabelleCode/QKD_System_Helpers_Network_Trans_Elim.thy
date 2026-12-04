theory QKD_System_Helpers_Network_Trans_Elim
  imports QKD_System_Helpers_Trans_Elim QKD_System_ActsDisj
begin

context QKD_Network
begin

lemma network_invariant_step[consumes 9, case_names
    Ext_Receive
    Ext_Send]:
  assumes "reachable System.ioa s"
    and "P s"
    and "a ∉ act apps.ioa"
    and "a ∉ act kmes.ioa"
    and "a ∉ act bridges.ioa"
    and "a ∉ act qkd_layer.ioa"
    and "a ∈ act network.ioa"
    and "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps, kmes, bridges, qkd, net')"
    and "⋀sender rcpt msg all.
         ⟦a = Receive sender rcpt msg;
          all = (appID ` nodes) ∪ (kmeID ` nodes) ∪ ⋃(bridgeIDs ` nodes) ∪ qkdID ` (⋃(bridgeIDs ` nodes));
          rcpt ∉ all;
          can_send net sender rcpt msg;
          net' = rmv_msg net sender rcpt msg⟧ ⟹ P t"
    and "⋀sender rcpt msg all.
         ⟦a = Send sender rcpt msg;
          all = (appID ` nodes) ∪ (kmeID ` nodes) ∪ ⋃(bridgeIDs ` nodes) ∪ qkdID ` (⋃(bridgeIDs ` nodes));
          sender ∉ all;
          net' = add_msg net sender rcpt msg⟧ ⟹ P t"
  shows "s ─a─System.ioa→ t ⟶ P t"
proof
  let ?all = "(appID ` nodes) ∪ (kmeID ` nodes) ∪ ⋃(bridgeIDs ` nodes) ∪ qkdID ` (⋃(bridgeIDs ` nodes))"
  assume sat_trans:"s ─a─System.ioa→ t"
  then have trans_net:"net ─a─network.ioa→ net'"
    using System_trans_elim[OF sat_trans assms(8,9)] assms(7) by force
  have "a ∈ act System.ioa"
    by (smt (verit) assms(7) par_actR)
  then have "a ∈ {Send sender rcpt msg | sender rcpt msg. sender ∉ ?all} ∪
                 {Receive sender rcpt msg | sender rcpt msg. rcpt ∉ ?all}"
    using acts_only_netw assms(3-6) by blast
  then consider "∃sender rcpt msg. a = Send sender rcpt msg ∧ sender ∉ ?all" | "∃sender rcpt msg. a = Receive sender rcpt msg ∧ rcpt ∉ ?all"
    by blast
  then show "P t"
  proof cases
    case 1
    then obtain sender rcpt msg where "a = Send sender rcpt msg"
                                and "sender ∉ ?all"
      by metis
    moreover have "net' = add_msg net sender rcpt msg"
      using trans_net calculation(1) unfolding trans_of_def by force
    ultimately show ?thesis
      using assms(11) by blast
  next
    case 2
    then obtain sender rcpt msg where "a = Receive sender rcpt msg"
                                and "rcpt ∉ ?all"
      by metis
    moreover have "can_send net sender rcpt msg"
      using trans_net calculation(1) unfolding trans_of_def by auto
    moreover have "net' = rmv_msg net sender rcpt msg"
      using trans_net calculation(1) unfolding trans_of_def by force
    ultimately show ?thesis
      using assms(10) by blast
  qed
qed

end

end