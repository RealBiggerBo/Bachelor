theory QKD_System_Helpers_Bridge_Trans_Elim
  imports QKD_System_Helpers_Trans_Elim QKD_System_ActsDisj
begin

context QKD_Network
begin

lemma bridges_trans_elim [elim]:
  assumes "bridges ─a─bridges.ioa→ bridges'"
  shows "(a ∈ act (bridge.ioa b n) ∧ n ∈ nodes ∧ b ∈ bridgeIDs n ⟶ bridges (n,b) ─a─bridge.ioa b n→ bridges' (n,b)) ∧ 
         (a ∉ act (bridge.ioa b n) ∨ n ∉ nodes ∨ b ∉ bridgeIDs n ⟶ bridges (n,b) = bridges' (n,b))"
  using set_ioa_trans_elim[OF assms] by fast

lemma bridge_invariant_step[consumes 7, case_names 
    Tick_GetKey
    Master_KeyResponse
    Slave_GetKeyWithID
    Slave_KeyResponse
    Receive_Stutter
    Send]:
  assumes "reachable System.ioa s"
    and "P s"
    and "n ∈ nodes"
    and "b ∈ bridgeIDs n"
    and "a ∈ act (bridge.ioa b n)"
    and "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps, kmes, bridges', qkd, net')"
    and "⋀slaveBridge otherKme qkd kme msgs.
         ⟦a = TimerTick b; net' = net;
          bridges (n,b) = IoaState (Bridge True slaveBridge otherKme qkd kme) msgs;
          bridges' = bridges((n,b) := IoaState (Bridge True slaveBridge otherKme qkd kme) (msgs ∪ {(b, qkd, GetKey qkd otherKme)}))⟧ ⟹ P t"
    and "⋀slaveBridge otherKme qkd kme msgs keyID keyVal.
         ⟦a = Receive qkd b (KeyResponse keyID keyVal); net' = rmv_msg net qkd b (KeyResponse keyID keyVal);
          can_send net qkd b (KeyResponse keyID keyVal);
          bridges (n,b) = IoaState (Bridge True slaveBridge otherKme qkd kme) msgs;
          bridges' = bridges((n,b) := IoaState (Bridge True slaveBridge otherKme qkd kme) (msgs ∪ {(b, kme, KMPost otherKme keyID keyVal), (b, slaveBridge, BridgeIDRelay keyID)}))⟧ ⟹ P t"
    and "⋀masterBridge otherKme qkd kme msgs keyID.
         ⟦a = Receive masterBridge b (BridgeIDRelay keyID); net' = rmv_msg net masterBridge b (BridgeIDRelay keyID);
          can_send net masterBridge b (BridgeIDRelay keyID);
          bridges (n,b) = IoaState (Bridge False masterBridge otherKme qkd kme) msgs;
          bridges' = bridges((n,b) := IoaState (Bridge False masterBridge otherKme qkd kme) (msgs ∪ {(b, qkd, GetKeyWithID qkd otherKme keyID)}))⟧ ⟹ P t"
    and "⋀masterBridge otherKme qkd kme msgs keyID keyVal.
         ⟦a = Receive qkd b (KeyResponse keyID keyVal); net' = rmv_msg net qkd b (KeyResponse keyID keyVal);
          can_send net qkd b (KeyResponse keyID keyVal);
          bridges (n,b) = IoaState (Bridge False masterBridge otherKme qkd kme) msgs;
          bridges' = bridges((n,b) := IoaState (Bridge False masterBridge otherKme qkd kme) (msgs ∪ {(b, kme, KMPost otherKme keyID keyVal)}))⟧ ⟹ P t"
    and "⋀sender msg.
         ⟦a = Receive sender b msg; net' = rmv_msg net sender b msg;
          can_send net sender b msg;
          bridges = bridges'⟧ ⟹ P t"
    and "⋀msgs rcpt msg bridgeState.
         ⟦a = Send b rcpt msg; net' = add_msg net b rcpt msg;
          (b, rcpt, msg) ∈ msgs;
          bridges (n,b) = IoaState bridgeState msgs;
          bridges' = bridges((n,b) := IoaState bridgeState (msgs - {(b, rcpt, msg)}))⟧ ⟹ P t"
  shows "s ─a─System.ioa→ t ⟶ P t"
proof
  assume sat_trans:"s ─a─System.ioa→ t"
  note sys_trans = System_trans_elim[OF sat_trans assms(6,7)]
  have "a ∈ act bridges.ioa ⟶ bridges ─a─bridges.ioa→ bridges'"
    using sys_trans by fast
  moreover have "a ∈ act bridges.ioa"
    using assms(3-5) unfolding actions_of_set_ioa by fast
  ultimately have bridges_trans:"bridges ─a─bridges.ioa→ bridges'"
    by fastforce
  then have bridge_node_trans: "bridges (n,b) ─a─bridge.ioa b n→ bridges' (n,b)"
    using assms(3,4,5) bridges_trans_elim[OF bridges_trans] by blast
  have "⋀n' b'. ⟦n' ∈ nodes; b' ∈ bridgeIDs n'; b' ≠ b⟧ ⟹ bridges (n',b') = bridges' (n',b')"
    using bridges_trans_elim[OF bridges_trans] actsDisj_bridge_bridge assms(3-5) by blast
  then have "⋀s. ⟦s ∈ Sigma nodes bridgeIDs; s ≠ (n,b)⟧ ⟹ bridges s = bridges' s"
    using bridges_trans_elim[OF bridges_trans] assms(3-5) 
    by (metis (no_types, opaque_lifting) SigmaE bridge_determines_node)
  moreover have "⋀s. ⟦s ∉ Sigma nodes bridgeIDs⟧ ⟹ bridges s = bridges' s"
    using bridges_trans unfolding trans_of_set_ioa apply (simp; auto)
    by metis+
  ultimately have bridges': "bridges' = bridges ((n,b) := bridges' (n,b))"
    apply (intro ext)
    by (metis fun_upd_apply)
  consider "a = TimerTick b" | "∃sender msg. a = Receive sender b msg" | "∃rcpt msg. a = Send b rcpt msg"
    using assms(5) unfolding actions_def asig_projections asig_of_def 
    by (auto split: if_splits)
  then show "P t"
  proof cases
    case 1
    then have "a ∉ act network.ioa"
      unfolding actions_def asig_projections asig_of_def by force
    then have net_eq:"net' = net"
      using sys_trans by fast
    then show ?thesis
    proof (cases "bridges (n,b)")
      case (IoaState state msgs)
      then show ?thesis
      proof (cases state)
        case (Bridge isMaster otherBridge otherKme qkd kme)
        then show ?thesis
        proof (cases isMaster)
          case True
          then have "bridges' (n,b) = IoaState (Bridge True otherBridge otherKme qkd kme) (msgs ∪ {(b, qkd, GetKey qkd otherKme)})"
            using 1 bridge_node_trans IoaState Bridge unfolding trans_of_def actions_def apply simp 
            unfolding asig_projections asig_of_def apply auto
            using bridge_step.cases apply blast+
            by (meson Tick_GetKey)
          then show "P t"
            using IoaState Bridge bridges' True assms(8)[OF 1 net_eq] by simp
        next
          case False
          then have "bridges' (n,b) = bridges (n,b)"
            using 1 bridge_node_trans IoaState Bridge unfolding trans_of_def actions_def apply simp 
            unfolding asig_projections asig_of_def apply auto
            using bridge_step.cases by blast+
          then show ?thesis
            using bridges' assms(2,6,7) net_eq by simp
        qed
      qed
    qed
  next
    case 2
    then obtain sender msg where a_split:"a = Receive sender b msg"
      by blast
    then have "a ∈ act network.ioa"
      unfolding actions_def asig_projections asig_of_def by auto
    then have net_trans:"net ─a─network.ioa→ net'"
      using sys_trans by force
    then have net_step:"net' = rmv_msg net sender b msg"
      using a_split unfolding trans_of_def by auto
    then have rec_in_net: "can_send net sender b msg"
      using net_trans a_split unfolding trans_of_def by simp
    show ?thesis
    proof (cases "bridges (n,b)")
      case (IoaState state msgs)
      show ?thesis
      proof (cases state)
        case (Bridge isMaster otherBridge otherKme qkd kme)
        show ?thesis
        proof (cases isMaster)
          case True
          show "P t"
          proof (cases "∃keyID keyVal. msg = KeyResponse keyID keyVal")
            case True
            then obtain keyID keyVal where msg_split:"msg = KeyResponse keyID keyVal"
              by blast
            then show ?thesis
            proof(cases "sender = qkd")
              case True
              then have "bridges' (n,b) = IoaState (Bridge True otherBridge otherKme qkd kme) (msgs ∪ {(b, kme, KMPost otherKme keyID keyVal), (b, otherBridge, BridgeIDRelay keyID)})"
                using a_split assms(5) bridge_node_trans IoaState Bridge ‹isMaster› msg_split unfolding trans_of_def apply simp
                unfolding actions_def asig_projections asig_of_def apply simp
                using bridge_step.cases apply auto
                        apply fast
                       apply blast+
                using QKD_ETSI_Bridge.Master_KeyResponse apply meson
                using QKD_ETSI_Bridge.Master_KeyResponse by meson
              then show ?thesis
                using IoaState Bridge ‹isMaster› net_step assms(9) a_split msg_split rec_in_net bridges' True 
                by force
            next
              case False
              then have "bridges' (n,b) = bridges (n,b)"
                using a_split assms(4) bridge_node_trans IoaState Bridge ‹isMaster› unfolding trans_of_def apply simp
                unfolding actions_def asig_projections asig_of_def
                by (simp add: bridge_step.simps)
              then show ?thesis
                using bridges' assms(2,3,6,7) assms(12)[OF a_split net_step rec_in_net] by fastforce
            qed
          next
            case False
            then have "bridges' (n,b) = bridges (n,b)"
              using a_split assms(4) bridge_node_trans IoaState Bridge ‹isMaster› unfolding trans_of_def apply simp
              unfolding actions_def asig_projections asig_of_def 
              by (simp add: bridge_step.simps)
            then show ?thesis
              using bridges' assms(2,3,6,7) assms(12)[OF a_split net_step rec_in_net] by fastforce
          qed
        next
          case False
          show "P t"
          proof (cases "∃keyID keyVal. msg = KeyResponse keyID keyVal")
            case True
            then obtain keyID keyVal where msg_split:"msg = KeyResponse keyID keyVal"
              by blast
            then show ?thesis
            proof(cases "sender = qkd")
              case True
              then have "bridges' (n,b) = IoaState (Bridge False otherBridge otherKme qkd kme ) (msgs ∪ {(b,kme, KMPost otherKme keyID keyVal)})"
                using a_split assms(5) bridge_node_trans IoaState Bridge ‹¬isMaster› msg_split unfolding trans_of_def apply simp
                unfolding actions_def asig_projections asig_of_def apply simp
                using bridge_step.cases apply auto
                    apply fast
                apply blast+
                using QKD_ETSI_Bridge.Slave_KeyResponse by meson
              then show ?thesis
                using IoaState Bridge ‹¬isMaster› net_step assms(11) a_split msg_split rec_in_net bridges' True 
                by auto
            next
              case False
              then have "bridges' (n,b) = bridges (n,b)"
                using a_split assms(4) bridge_node_trans IoaState Bridge ‹¬isMaster› msg_split unfolding trans_of_def apply simp
                unfolding actions_def asig_projections asig_of_def
                by (simp add: bridge_step.simps)
              then show ?thesis
                using bridges' assms(2,3,6,7) assms(12)[OF a_split net_step rec_in_net] by fastforce
            qed
          next
            case False
            then show ?thesis 
            proof (cases "∃keyID. msg = BridgeIDRelay keyID")
              case True
              then obtain keyID where msg_split:"msg = BridgeIDRelay keyID"
                by blast
              show ?thesis
              proof(cases "sender = otherBridge")
                case True
                then have "bridges' (n,b) = IoaState (Bridge False otherBridge otherKme qkd kme) (msgs ∪ {(b, qkd, GetKeyWithID qkd otherKme keyID)})"
                  using a_split assms(5) bridge_node_trans IoaState Bridge msg_split ‹¬isMaster› unfolding trans_of_def apply simp
                  unfolding actions_def asig_projections asig_of_def apply simp
                  using bridge_step.cases apply auto
                      apply fast
                     apply blast+
                  using Slave_GetKeyWithID by fast
                then show ?thesis
                  using IoaState Bridge ‹¬isMaster› net_step assms(10) a_split msg_split rec_in_net bridges' True by auto
              next
                case False
                then have "bridges' (n,b) = bridges (n,b)"
                  using a_split assms(4) bridge_node_trans IoaState Bridge ‹¬isMaster› ‹∄keyID keyVal. msg = KeyResponse keyID keyVal› 
                  unfolding trans_of_def actions_def asig_projections asig_of_def
                  by (simp add: bridge_step.simps)
                then show ?thesis
                  using bridges' assms(2,3,6,7) assms(12)[OF a_split net_step rec_in_net] by fastforce
              qed
            next
              case False
              then have "bridges' (n,b) = bridges (n,b)"
                using a_split assms(4) bridge_node_trans IoaState Bridge ‹¬isMaster› ‹∄keyID keyVal. msg = KeyResponse keyID keyVal› 
                unfolding trans_of_def actions_def asig_projections asig_of_def
                by (simp add: bridge_step.simps)
              then show ?thesis
                using bridges' assms(2,3,6,7) assms(12)[OF a_split net_step rec_in_net] by fastforce
            qed
          qed
        qed
      qed
    qed
  next
    case 3
    then have "a ∈ act network.ioa"
      unfolding actions_def asig_projections asig_of_def by auto
    then have net_trans:"net ─a─network.ioa→ net'"
      using sys_trans by force
    obtain rcpt msg where a_split:"a = Send b rcpt msg"
      using 3 by blast
    then have net':"net' = add_msg net b rcpt msg"
      using net_trans unfolding trans_of_def by auto
    then show ?thesis
    proof (cases "bridges (n,b)")
      case (IoaState state msgs)
      then have "(b, rcpt, msg) ∈ msgs"
        using bridge_node_trans a_split unfolding trans_of_def apply simp
        by (meson bridge.valid_ins)
      moreover have "bridges' (n,b) = IoaState state (msgs - {(b, rcpt, msg)})"
        using bridge_node_trans a_split IoaState unfolding trans_of_def apply simp
        by (simp add: bridge.valid_ins)
      ultimately show ?thesis
        using assms(13) a_split net' IoaState bridges' by presburger
    qed
  qed
qed

end

end