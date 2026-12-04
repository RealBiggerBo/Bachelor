theory QKD_System_Helpers_App_Trans_Elim
  imports QKD_System_Helpers_Trans_Elim QKD_System_ActsDisj
begin

context QKD_Network
begin

lemma apps_trans_elim [elim]:
  assumes "apps ─a─apps.ioa→ apps'"
  shows "(a ∈ act (app.ioa n) ∧ n ∈ nodes ⟶ apps n ─a─app.ioa n→ apps' n) ∧ 
         (a ∉ act (app.ioa n) ∨ n ∉ nodes ⟶ apps n = apps' n)"
  using set_ioa_trans_elim[OF assms] by blast

lemma app_invariant_step[consumes 6, case_names 
    Master_RequestKey
    Master_KeyResponse
    Slave_AppIDRelay
    Slave_KeyResponse
    Receive_Stutter
    Send]:
  assumes "reachable System.ioa s"
    and "P s"
    and "n ∈ nodes"
    and "a ∈ act (app.ioa n)"
    and "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps', kmes, bridges, qkd, net')"
    and "⋀sae kme keys msgs.
         ⟦a = RequestKey (appID n); net' = net;
          apps n = IoaState (App True sae kme keys) msgs;
          apps' = apps(n := IoaState (App True sae kme keys) (msgs ∪ {(appID n, kme, GetKey kme sae)}))⟧ ⟹ P t"
    and "⋀sae kme keys msgs keyID keyVal.
         ⟦a = Receive kme (appID n) (KeyResponse keyID keyVal); net' = rmv_msg net kme (appID n) (KeyResponse keyID keyVal);
          can_send net kme (appID n) (KeyResponse keyID keyVal);
          apps n = IoaState (App True sae kme keys) msgs;
          apps' = apps(n := IoaState (App True sae kme (keys ∪ {(keyID, keyVal)})) (msgs ∪ {(appID n, sae, AppIDRelay keyID)}))⟧ ⟹ P t"
    and "⋀sae kme keys msgs sender keyID.
         ⟦a = Receive sender (appID n) (AppIDRelay keyID); net' = rmv_msg net sender (appID n) (AppIDRelay keyID);
          can_send net sender (appID n) (AppIDRelay keyID);
          apps n = IoaState (App False sae kme keys) msgs;
          apps' = apps(n := IoaState (App False sae kme keys) (msgs ∪ {(appID n, kme, GetKeyWithID kme sae keyID)}))⟧ ⟹ P t"
    and "⋀sae kme keys msgs keyID keyVal.
         ⟦a = Receive kme (appID n) (KeyResponse keyID keyVal); net' = rmv_msg net kme (appID n) (KeyResponse keyID keyVal);
          can_send net kme (appID n) (KeyResponse keyID keyVal);
          apps n = IoaState (App False sae kme keys) msgs;
          apps' = apps(n := IoaState (App False sae kme (keys ∪ {(keyID, keyVal)})) msgs)⟧ ⟹ P t"
    and "⋀sae kme keys msgs sender msg.
         ⟦a = Receive sender (appID n) msg; net' = rmv_msg net sender (appID n) msg;
          can_send net sender (appID n) msg;
          apps = apps'⟧ ⟹ P t"
    and "⋀msgs rcpt msg appState.
         ⟦a = Send (appID n) rcpt msg; net' = add_msg net (appID n) rcpt msg;
          (appID n, rcpt, msg) ∈ msgs;
          apps n = IoaState appState msgs;
          apps' = apps(n := IoaState appState (msgs - {(appID n, rcpt, msg)}))⟧ ⟹ P t"
  shows "s ─a─System.ioa→ t ⟶ P t"
proof
  assume sat_trans:"s ─a─System.ioa→ t"
  note sys_trans = System_trans_elim[OF sat_trans assms(5,6)]
  have apps_trans:"apps ─a─apps.ioa→ apps'"
    using sys_trans assms(3,4) unfolding actions_of_set_ioa by blast
  then have app_node_trans: "apps n ─a─app.ioa n→ apps' n"
    using assms(3,4) apps_trans_elim by blast
  moreover have other_apps_eq: "⋀n'. ⟦n' ∈ nodes; n' ≠ n⟧ ⟹ apps n' = apps' n'"
    using apps_trans_elim[OF apps_trans] actsDisj_app_app assms(3,4) by blast
  moreover have "⋀n'. ⟦n' ∉ nodes⟧ ⟹ apps n' = apps' n'"
    using apps_trans unfolding trans_of_set_ioa by simp
  ultimately have apps': "apps' = apps (n := apps' n)"
    by fastforce
  consider "a = RequestKey (appID n)" | "∃sender msg. a = Receive sender (appID n) msg" | "∃rcpt msg. a = Send (appID n) rcpt msg"
    using assms(4) unfolding actions_def asig_projections asig_of_def apply auto
    by (metis insert_iff empty_iff)
  then show "P t"
  proof cases
    case 1
    then have "a ∉ act network.ioa"
      unfolding actions_def asig_projections asig_of_def by force
    then have net_eq:"net' = net"
      using sys_trans by fast
    then show ?thesis
    proof (cases "apps n")
      case (IoaState state msgs)
      then show ?thesis
      proof (cases state)
        case (App isMaster sae kme keys)
        then show ?thesis
        proof (cases isMaster)
          case True
          then have "apps' n = IoaState (App True sae kme keys) (msgs ∪ {(appID n, kme, GetKey kme sae)})"
            using 1 assms(4) app_node_trans IoaState App unfolding trans_of_def actions_def apply simp 
            unfolding asig_projections asig_of_def apply auto
            using app_step.cases apply blast+
            by (meson Master_GetKey)
          then show "P t"
            using IoaState App apps' True assms(7)[OF 1 net_eq] by simp
        next
          case False
          then have "apps' n = apps n"
            using 1 assms(4) app_node_trans IoaState App unfolding trans_of_def actions_def apply simp 
            unfolding asig_projections asig_of_def apply auto
            using app_step.cases by blast+
          then show ?thesis
            using apps' assms(2,5,6) net_eq by simp
        qed
      qed
    qed
  next
    case 2
    then obtain sender msg where a_split:"a = Receive sender (appID n) msg"
      by blast
    then have "a ∈ act network.ioa"
      unfolding actions_def asig_projections asig_of_def by auto
    then have net_trans:"net ─a─network.ioa→ net'"
      using sys_trans by force
    then have net_step:"net' = rmv_msg net sender (appID n) msg"
      using a_split unfolding trans_of_def by auto
    then have rec_in_net: "can_send net sender (appID n) msg"
      using net_trans a_split unfolding trans_of_def by simp
    show ?thesis
    proof (cases "apps n")
      case (IoaState state msgs)
      show ?thesis
      proof (cases state)
        case (App isMaster sae kme keys)
        show ?thesis
        proof (cases isMaster)
          case True
          show "P t"
          proof (cases "∃keyID keyVal. msg = KeyResponse keyID keyVal")
            case True
            then obtain keyID keyVal where msg_split:"msg = KeyResponse keyID keyVal"
              by blast
            then show ?thesis
            proof(cases "sender = kme")
              case True
              then have "apps' n = IoaState (App True sae kme (keys ∪ {(keyID, keyVal)})) (msgs ∪ {(appID n, sae, AppIDRelay keyID)})"
                using a_split assms(4) app_node_trans IoaState App ‹isMaster› msg_split unfolding trans_of_def apply simp
                unfolding actions_def asig_projections asig_of_def apply simp
                using app_step.cases apply auto
                     apply fast
                    apply blast+
                using QKD_App.Master_KeyResponse apply meson
                using QKD_App.Master_KeyResponse by meson
              then show ?thesis
                using IoaState App ‹isMaster› net_step assms(8) a_split msg_split rec_in_net apps' True by force
            next
              case False
              then have "apps' n = apps n"
                using a_split assms(4) app_node_trans IoaState App ‹isMaster› unfolding trans_of_def apply simp
                unfolding actions_def asig_projections asig_of_def 
                by (simp add: app_step.simps)
              then show ?thesis
                using apps' assms(2,5,6) net_step assms(11)[OF a_split net_step rec_in_net] by fastforce
            qed
          next
            case False
            then have "apps' n = apps n"
              using a_split assms(4) app_node_trans IoaState App ‹isMaster› unfolding trans_of_def apply simp
              unfolding actions_def asig_projections asig_of_def 
              by (simp add: app_step.simps)
            then show ?thesis
              using apps' assms(2,5,6) net_step assms(11)[OF a_split net_step rec_in_net] by fastforce
          qed
        next
          case False
          show "P t"
          proof (cases "∃keyID keyVal. msg = KeyResponse keyID keyVal")
            case True
            then obtain keyID keyVal where msg_split:"msg = KeyResponse keyID keyVal"
              by blast
            then show ?thesis
            proof(cases "sender = kme")
              case True
              then have "apps' n = IoaState (App False sae kme (keys ∪ {(keyID, keyVal)})) msgs"
                using a_split assms(4) app_node_trans IoaState App ‹¬isMaster› msg_split unfolding trans_of_def apply simp
                unfolding actions_def asig_projections asig_of_def apply simp
                using app_step.cases apply auto
                  apply fast
                apply blast
                using QKD_App.Slave_KeyResponse by meson
              then show ?thesis
                using IoaState App ‹¬isMaster› net_step assms(10) a_split msg_split rec_in_net apps' True by force
            next
              case False
              then have "apps' n = apps n"
                using a_split assms(4) app_node_trans IoaState App msg_split ‹¬isMaster›
                unfolding trans_of_def actions_def asig_projections asig_of_def
                by (simp add: app_step.simps)
              then show ?thesis
                using apps' assms(2,5,6) net_step assms(11)[OF a_split net_step rec_in_net] by fastforce
            qed
          next
            case False
            then show ?thesis 
            proof (cases "∃keyID. msg = AppIDRelay keyID")
              case True
              then obtain keyID where msg_split:"msg = AppIDRelay keyID"
                by blast
              then have "apps' n = IoaState (App False sae kme keys) (msgs ∪ {(appID n, kme, GetKeyWithID kme sae keyID)})"
                using a_split assms(4) app_node_trans IoaState App ‹¬isMaster› unfolding trans_of_def apply simp
                unfolding actions_def asig_projections asig_of_def apply simp
                using app_step.cases apply auto
                    apply fast
                   apply blast+
                using Slave_GetKey by fast
              then show ?thesis
                using IoaState App ‹¬isMaster› net_step assms(9) a_split msg_split rec_in_net apps' by presburger
            next
              case False
              then have "apps' n = apps n"
                using a_split assms(4) app_node_trans IoaState App ‹¬isMaster› ‹∄keyID keyVal. msg = KeyResponse keyID keyVal› 
                unfolding trans_of_def actions_def asig_projections asig_of_def
                by (simp add: app_step.simps)
              then show ?thesis
                using apps' assms(2,5,6) net_step assms(11)[OF a_split net_step rec_in_net] by fastforce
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
    obtain rcpt msg where a_split:"a = Send (appID n) rcpt msg"
      using 3 by blast
    then have net':"net' = add_msg net (appID n) rcpt msg"
      using net_trans unfolding trans_of_def by auto
    then show ?thesis
    proof (cases "apps n")
      case (IoaState state msgs)
      then have "(appID n, rcpt, msg) ∈ msgs"
        using app_node_trans a_split unfolding trans_of_def apply simp
        by (meson app.valid_ins)
      moreover have "apps' n = IoaState state (msgs - {(appID n, rcpt, msg)})"
        using calculation app_node_trans a_split IoaState unfolding trans_of_def apply simp
        by (simp add: app.valid_ins)
      ultimately show ?thesis
        using assms(12) a_split net' IoaState apps' by presburger
    qed
  qed
qed
end

end