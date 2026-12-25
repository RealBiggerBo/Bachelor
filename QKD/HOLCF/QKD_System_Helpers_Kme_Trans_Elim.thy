theory QKD_System_Helpers_Kme_Trans_Elim
  imports QKD_System_Helpers_Trans_Elim QKD_System_ActsDisj
begin

inductive_cases kme_step_KMPostE:
  "kme_step enc dec (Kme store route saeToKme bridgeIDs kmeIDs)
     (Receive sender rcpt (KMPost otherKme keyID keyVal)) st' sent"
inductive_cases kme_step_KMPutE:
  "kme_step enc dec (Kme store route saeToKme bridgeIDs kmeIDs)
     (Receive sender rcpt (KMPut otherKme keyID None)) st' sent"
inductive_cases kme_step_GetKeyE:
  "kme_step enc dec (Kme store route saeToKme bridgeIDs kmeIDs)
     (Receive sender rcpt (GetKey host slaveSae)) st' sent"
inductive_cases kme_step_KMPutReserveE:
  "kme_step enc dec (Kme store route saeToKme bridgeIDs kmeIDs)
     (Receive sender rcpt (KMPut otherKme keyID (Some slaveSae))) st' sent"
inductive_cases kme_step_GetKeyWithIDE:
  "kme_step enc dec (Kme store route saeToKme bridgeIDs kmeIDs)
     (Receive sender rcpt (GetKeyWithID host masterSae keyID)) st' sent"
inductive_cases kme_step_GetKeyWithID_RecE:
  "kme_step enc dec (Kme store route saeToKme bridgeIDs kmeIDs)
     (Receive sender rcpt (KMGet masterSae keyID keyID2 slaveSae)) st' sent"

inductive_cases kme_step_GetKey_ReservedE:
  "kme_step enc dec (KmeWaitReserve keyID saeID store route saeToKme bridgeIDs kmeIDs)
      (Receive sender rcpt OK) st' sent"

inductive_cases kme_step_GetKeyWithID_IDNotFound_ReservedE:
  "kme_step enc dec (KmeWaitHop masterSae slaveSae nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
      (Receive sender rcpt OK) st' sent"
inductive_cases kme_step_GetKeyWithID_IDNotFound_ReturnE:
  "kme_step enc dec (KmeWaitHop masterSae slaveSae nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
      (Receive sender rcpt (KMKeyResponse encKeyID keyID keyVal')) st' sent"

inductive_cases kme_step_KMGetKeyWithID_IDNotFound_ReservedE:
  "kme_step enc dec (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
      (Receive sender rcpt OK) st' sent"
inductive_cases kme_step_KMGetKeyWithID_IDNotFound_ReturnE:
  "kme_step enc dec (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
      (Receive sender rcpt (KMKeyResponse encKeyID keyID keyVal')) st' sent"

context QKD_Network
begin

lemma kmes_trans_elim [elim]:
  assumes "kmes \<midarrow>a\<midarrow>kmes.ioa\<rightarrow> kmes'"
  shows "(a \<in> act (kme.ioa n) \<and> n \<in> nodes \<longrightarrow> kmes n \<midarrow>a\<midarrow>kme.ioa n\<rightarrow> kmes' n) \<and> 
         (a \<notin> act (kme.ioa n) \<or> n \<notin> nodes \<longrightarrow> kmes n = kmes' n)"
  using set_ioa_trans_elim[OF assms] by blast

lemma kme_invariant_step[consumes 6, case_names 
    KMPost_NewKeyVal
    KMPut_Confirm
    GetKey
    KMPut_Reserve
    GetKey_Reserved
    GetKeyWithID_IDFound
    GetKeyWithID_IDNotFound
    GetKeyWithID_IDNotFound_Reserved
    KMGetKeyWithID_IDFound
    KMGetKeyWithID_IDNotFound
    KMGetKeyWithID_IDNotFound_Reserved
    KMGetKeyWithID_IDNotFound_Return
    GetKeyWithID_IDNotFound_Return
    Receive_Stutter
    Send]:
  assumes "reachable System.ioa s"
    and "P s"
    and "n \<in> nodes"
    and "a \<in> act (kme.ioa n)"
    and "s = (apps, kmes, bridges, qkd, net)"
    and "t = (apps, kmes', bridges, qkd, net')"
    and "\<And>sender otherKme keyID keyVal store route saeToKme bridgeIDs kmeIDs msgs.
         \<lbrakk>a = Receive sender (kmeID n) (KMPost otherKme keyID keyVal); net' = rmv_msg net sender (kmeID n) (KMPost otherKme keyID keyVal);
          can_send net sender (kmeID n) (KMPost otherKme keyID keyVal);
          sender \<in> bridgeIDs;
          kmes n = IoaState (Kme store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (Kme (keyStore_add store keyID (Some keyVal) otherKme) route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, sender, OK), (kmeID n, otherKme, KMPut (kmeID n) keyID None)}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>sender otherKme keyID store route saeToKme bridgeIDs kmeIDs msgs.
         \<lbrakk>a = Receive sender (kmeID n) (KMPut otherKme keyID None); net' = rmv_msg net sender (kmeID n) (KMPut otherKme keyID None);
          can_send net sender (kmeID n) (KMPut otherKme keyID None);
          sender \<in> kmeIDs;
          kmes n = IoaState (Kme store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (Kme (keyStore_confirm store keyID otherKme) route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, sender, OK)}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>sender host slaveSae store route saeToKme bridgeIDs kmeIDs msgs keyID val.
         \<lbrakk>a = Receive sender (kmeID n) (GetKey host slaveSae); net' = rmv_msg net sender (kmeID n) (GetKey host slaveSae);
          can_send net sender (kmeID n) (GetKey host slaveSae);
          store keyID = Some (Some val, route slaveSae, True, None);
          kmes n = IoaState (Kme store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (KmeWaitReserve keyID sender store route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, route slaveSae, KMPut (kmeID n) keyID (Some slaveSae))}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>sender otherKme slaveSae store route saeToKme bridgeIDs kmeIDs msgs keyID.
         \<lbrakk>a = Receive sender (kmeID n) (KMPut otherKme keyID (Some slaveSae)); net' = rmv_msg net sender (kmeID n) (KMPut otherKme keyID (Some slaveSae));
          can_send net sender (kmeID n) (KMPut otherKme keyID (Some slaveSae));
          sender \<in> kmeIDs;
          kmes n = IoaState (Kme store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (Kme (keyStore_reserve store keyID slaveSae) route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, otherKme, OK)}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>sender store keyID val conf res saeID route saeToKme bridgeIDs kmeIDs msgs.
         \<lbrakk>a = Receive sender (kmeID n) OK; net' = rmv_msg net sender (kmeID n) OK;
          can_send net sender (kmeID n) OK;
          store keyID = Some (Some val, sender, conf, res);
          kmes n = IoaState (KmeWaitReserve keyID saeID store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (Kme (keyStore_remove store keyID) route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, saeID, KeyResponse keyID val)}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>sender host store keyID val saeToKme masterSae route saeToKme bridgeIDs kmeIDs msgs.
         \<lbrakk>a = Receive sender (kmeID n) (GetKeyWithID host masterSae keyID); net' = rmv_msg net sender (kmeID n) (GetKeyWithID host masterSae keyID);
          can_send net sender (kmeID n) (GetKeyWithID host masterSae keyID);
          store keyID = Some (Some val, saeToKme masterSae, True, Some sender);
          kmes n = IoaState (Kme store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (Kme (keyStore_remove store keyID) route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, sender, KeyResponse keyID val)}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>sender host masterSae keyID store route nextKme keyID2 val2 saeToKme bridgeIDs kmeIDs msgs val.
         \<lbrakk>a = Receive sender (kmeID n) (GetKeyWithID host masterSae keyID); net' = rmv_msg net sender (kmeID n) (GetKeyWithID host masterSae keyID);
          can_send net sender (kmeID n) (GetKeyWithID host masterSae keyID);
          store keyID = None;
          route masterSae = nextKme;
          store keyID2 = Some (Some val2, nextKme, True, None);
          kmes n = IoaState (Kme store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (KmeWaitHop masterSae sender nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, nextKme, KMPut (kmeID n) keyID2 (Some (kmeID n)))}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>nextKme masterSae slaveSae keyID keyID2 store route saeToKme bridgeIDs kmeIDs msgs.
         \<lbrakk>a = Receive nextKme (kmeID n) OK; net' = rmv_msg net nextKme (kmeID n) OK;
          can_send net nextKme (kmeID n) OK;
          kmes n = IoaState (KmeWaitHop masterSae slaveSae nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (KmeWaitHop masterSae slaveSae nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, nextKme, KMGet masterSae keyID keyID2 slaveSae)}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>masterSae keyID keyID2 slaveSae store route saeToKme bridgeIDs kmeIDs msgs sender val val2.
         \<lbrakk>a = Receive sender (kmeID n) (KMGet masterSae keyID keyID2 slaveSae); net' = rmv_msg net sender (kmeID n) (KMGet masterSae keyID keyID2 slaveSae);
          can_send net sender (kmeID n) (KMGet masterSae keyID keyID2 slaveSae);
          store keyID = Some (Some val, saeToKme masterSae, True, Some slaveSae);
          store keyID2 = Some (Some val2, sender, True, Some sender);
          kmes n = IoaState (Kme store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (Kme (keyStore_remove (keyStore_remove store keyID) keyID2) route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, sender, KMKeyResponse keyID2 keyID (enc val val2))}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>nextKme masterSae keyID keyID2 slaveSae store val2 sender route keyID3 val3 saeToKme bridgeIDs kmeIDs msgs.
         \<lbrakk>a = Receive sender (kmeID n) (KMGet masterSae keyID keyID2 slaveSae); net' = rmv_msg net sender (kmeID n) (KMGet masterSae keyID keyID2 slaveSae);
          can_send net sender (kmeID n) (KMGet masterSae keyID keyID2 slaveSae);
          store keyID = None;
          store keyID2 = Some (Some val2, sender, True, Some sender);
          route masterSae = nextKme;
          store keyID3 = Some (Some val3, nextKme, True, None);
          kmes n = IoaState (Kme store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (KmeWaitHopRec keyID3 masterSae slaveSae sender nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, nextKme, KMPut (kmeID n) keyID3 (Some (kmeID n)))}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>nextKme prevKme masterSae keyID keyID2 slaveSae store sender route keyID3 saeToKme bridgeIDs kmeIDs msgs.
         \<lbrakk>a = Receive nextKme (kmeID n) OK; net' = rmv_msg net nextKme (kmeID n) OK;
          can_send net nextKme (kmeID n) OK;
          kmes n = IoaState (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, nextKme, KMGet masterSae keyID keyID3 slaveSae)}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>nextKme prevKme keyID keyVal' store keyID2 val2 keyID3 val3 masterSae route saeToKme bridgeIDs kmeIDs msgs slaveSae.
         \<lbrakk>a = Receive nextKme (kmeID n) (KMKeyResponse keyID3 keyID keyVal'); net' = rmv_msg net nextKme (kmeID n) (KeyResponse keyID keyVal');
          can_send net nextKme (kmeID n) (KMKeyResponse keyID3 keyID keyVal');
          store keyID2 = Some (Some val2, prevKme, True, Some prevKme);
          store keyID3 = Some (Some val3, nextKme, True, None);
          kmes n = IoaState (KmeWaitHopRec keyID3 masterSae slaveSae prevKme nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (Kme (keyStore_remove (keyStore_remove store keyID2) keyID3) route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, prevKme, KMKeyResponse keyID2 keyID (enc (dec keyVal' val3) val2))}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>nextKme keyID keyVal' store keyID2 val2 masterSae sender keyID3 val3 masterSae route saeToKme bridgeIDs kmeIDs msgs slaveSae.
         \<lbrakk>a = Receive nextKme (kmeID n) (KMKeyResponse keyID2 keyID keyVal'); net' = rmv_msg net nextKme (kmeID n) (KeyResponse keyID keyVal');
          can_send net nextKme (kmeID n) (KMKeyResponse keyID2 keyID keyVal');
          store keyID2 = Some (Some val2, nextKme, True, None);
          kmes n = IoaState (KmeWaitHop masterSae sender nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs) msgs;
          kmes' = kmes(n := IoaState (Kme (keyStore_remove store keyID2) route saeToKme bridgeIDs kmeIDs)
          (msgs \<union> {(kmeID n, sender, KeyResponse keyID (dec keyVal' val2))}))\<rbrakk> \<Longrightarrow> P t"
    and "\<And>sender msg.
         \<lbrakk>a = Receive sender (kmeID n) msg; net' = rmv_msg net sender (kmeID n) msg;
          can_send net sender (kmeID n) msg;
          kmes = kmes'\<rbrakk> \<Longrightarrow> P t"
    and "\<And>msgs rcpt msg appState.
         \<lbrakk>a = Send (kmeID n) rcpt msg; net' = add_msg net (kmeID n) rcpt msg;
          (kmeID n, rcpt, msg) \<in> msgs;
          kmes n = IoaState appState msgs;
          kmes' = kmes(n := IoaState appState (msgs - {(kmeID n, rcpt, msg)}))\<rbrakk> \<Longrightarrow> P t"
  shows "s \<midarrow>a\<midarrow>System.ioa\<rightarrow> t \<longrightarrow> P t"
proof
  assume sat_trans:"s \<midarrow>a\<midarrow>System.ioa\<rightarrow> t"
  note sys_trans = System_trans_elim[OF sat_trans assms(5,6)]
  have kmes_trans:"kmes \<midarrow>a\<midarrow>kmes.ioa\<rightarrow> kmes'"
    using sys_trans assms(3,4) unfolding actions_of_set_ioa by blast
  then have kme_node_trans: "kmes n \<midarrow>a\<midarrow>kme.ioa n\<rightarrow> kmes' n"
    using assms(3,4) kmes_trans_elim by blast
  moreover have other_kmes_eq: "\<And>n'. \<lbrakk>n' \<in> nodes; n' \<noteq> n\<rbrakk> \<Longrightarrow> kmes n' = kmes' n'"
    using kmes_trans_elim[OF kmes_trans] actsDisj_kme_kme assms(3,4) by blast
  moreover have "\<And>n'. \<lbrakk>n' \<notin> nodes\<rbrakk> \<Longrightarrow> kmes n' = kmes' n'"
    using kmes_trans unfolding trans_of_set_ioa by simp
  ultimately have kmes': "kmes' = kmes (n := kmes' n)"
    by fastforce
  consider "\<exists>sender msg. a = Receive sender (kmeID n) msg" | "\<exists>rcpt msg. a = Send (kmeID n) rcpt msg"
    using assms(4) unfolding actions_def asig_projections asig_of_def by auto
  then show "P t"
  proof cases
    case 1
    then obtain sender msg where a_split:"a = Receive sender (kmeID n) msg"
      by blast
    then have "a \<in> act network.ioa"
      unfolding actions_def asig_projections asig_of_def by auto
    then have net_trans:"net \<midarrow>a\<midarrow>network.ioa\<rightarrow> net'"
      using sys_trans by force
    then have net_step:"net' = rmv_msg net sender (kmeID n) msg"
      using a_split unfolding trans_of_def by auto
    then have rec_in_net: "can_send net sender (kmeID n) msg"
      using net_trans a_split unfolding trans_of_def by simp
    then show ?thesis
    proof (cases "kmes n")
      case (IoaState state msgs)
      then show ?thesis
      proof (cases state)
        case (Kme store route saeToKme bridgeIDs kmeIDs)
        then show ?thesis
        proof (cases "\<exists>otherKme keyID keyVal. msg = KMPost otherKme keyID keyVal")
          case True
          then obtain otherKme keyID keyVal where msg_split:"msg = KMPost otherKme keyID keyVal"
            by blast
          then show ?thesis
          proof (cases "sender \<in> bridgeIDs")
            case True
            then have "kmes' n = IoaState (Kme (keyStore_add store keyID (Some keyVal) otherKme) route saeToKme bridgeIDs kmeIDs)
                                          (msgs \<union> {(kmeID n, sender, OK), (kmeID n, otherKme, KMPut (kmeID n) keyID None)})"
              using a_split assms(4) kme_node_trans IoaState Kme msg_split unfolding trans_of_def apply simp
              unfolding actions_def asig_projections asig_of_def apply simp
              apply (auto elim: kme_step_KMPostE)
              using KMPost_NewKeyVal by fast+
            then show ?thesis
              using assms(7)[OF _ net_step] IoaState kmes' msg_split a_split Kme True rec_in_net by presburger
          next
            case False
            then have "kmes' n = kmes n"
              using kme_node_trans Kme msg_split a_split IoaState unfolding trans_of_def apply auto
              using kme_step.cases by (smt (verit, del_insts) kme_step_KMPostE)+
            then show ?thesis
              using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
          qed
        next
          case False
          then show ?thesis
          proof (cases "\<exists>otherKme keyID. msg = KMPut otherKme keyID None")
            case True
            then obtain otherKme keyID where msg_split:"msg = KMPut otherKme keyID None"
              by blast
            then show ?thesis
            proof (cases "sender \<in> kmeIDs")
              case True
              then have "kmes' n = IoaState (Kme (keyStore_confirm store keyID otherKme) route saeToKme bridgeIDs kmeIDs)
                                        (msgs \<union> {(kmeID n, sender, OK)})"
                using a_split assms(4) kme_node_trans IoaState Kme msg_split unfolding trans_of_def apply simp
                unfolding actions_def asig_projections asig_of_def apply simp
                apply (auto elim: kme_step_KMPutE)
                using KMPut_Confirm by fast+
              then show ?thesis
                using assms(8)[OF _ net_step] IoaState kmes' msg_split a_split Kme rec_in_net True by presburger
            next
              case False
              then have "kmes' n = kmes n"
                using kme_node_trans Kme msg_split a_split IoaState unfolding trans_of_def apply auto
                using kme_step.cases by (smt (verit, del_insts) kme_step_KMPutE)+
              then show ?thesis
                using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
            qed
          next
            case False
            then show ?thesis
            proof (cases "\<exists>host slaveSae. msg = GetKey host slaveSae")
              case True
              then obtain host slaveSae where msg_split:"msg = GetKey host slaveSae"
                by blast
              then show ?thesis
              proof (cases "\<exists>keyID val. store keyID = Some (Some val, route slaveSae, True, None)")
                case True
                then obtain keyID0 val0 where prem0: "store keyID0 = Some (Some val0, route slaveSae, True, None)"
                  by blast
                then obtain keyID val where prem: "store keyID = Some (Some val, route slaveSae, True, None)"
                                      and kn: "kmes' n = IoaState (KmeWaitReserve keyID sender store route saeToKme bridgeIDs kmeIDs)
                                      (msgs \<union> {(kmeID n, route slaveSae, KMPut (kmeID n) keyID (Some slaveSae))})"
                  using kme_node_trans Kme msg_split a_split IoaState unfolding trans_of_def apply auto
                  apply (smt (verit) Un_commute image_empty image_insert insert_is_Un ioa_state.inject kme_step_GetKeyE)
                  by (meson GetKey)
                show ?thesis
                  using assms(9)[OF _ net_step] IoaState kmes' kn msg_split a_split Kme prem rec_in_net by metis
              next
                case False
                then have "kmes' n = kmes n"
                  using kme_node_trans Kme msg_split a_split IoaState unfolding trans_of_def apply auto
                  using kme_step.cases by (smt (verit, del_insts) kme_step_GetKeyE)+
                then show ?thesis
                  using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
              qed
            next
              case False
              then show ?thesis
              proof (cases "\<exists>otherKme keyID slaveSae. msg = KMPut otherKme keyID (Some slaveSae)")
                case True
                then obtain otherKme keyID slaveSae where msg_split:"msg = KMPut otherKme keyID (Some slaveSae)"
                  by blast
                show ?thesis
                proof(cases "sender \<in> kmeIDs")
                  case True
                  then have "kmes' n = IoaState (Kme (keyStore_reserve store keyID slaveSae) route saeToKme bridgeIDs kmeIDs)
                                              (msgs \<union> {(kmeID n, otherKme, OK)})"
                    using a_split assms(4) kme_node_trans IoaState Kme msg_split unfolding trans_of_def apply simp
                    unfolding actions_def asig_projections asig_of_def apply simp
                    apply (auto elim: kme_step_KMPutReserveE)
                    using KMPut_Reserve by fast+
                  then show ?thesis
                    using assms(10)[OF _ net_step] IoaState kmes' msg_split a_split Kme rec_in_net True by presburger
                next
                  case False
                  then have "kmes' n = kmes n"
                    using kme_node_trans Kme msg_split a_split IoaState 
                    unfolding trans_of_def apply auto
                    by (smt (verit) kme_step_KMPutReserveE option.discI)+
                  then show ?thesis
                    using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
                qed
              next
                case False
                then show ?thesis
                proof (cases "\<exists>host masterSae keyID. msg = GetKeyWithID host masterSae keyID")
                  case True
                  then obtain host masterSae keyID where msg_split: "msg = GetKeyWithID host masterSae keyID"
                    by blast
                  then show ?thesis
                  proof (cases "\<exists>val. store keyID = Some (Some val, saeToKme masterSae, True, Some sender)")
                    case True
                    then obtain val where store_keyID: "store keyID = Some (Some val, saeToKme masterSae, True, Some sender)"
                      by blast
                    then have "kmes' n = IoaState (Kme (keyStore_remove store keyID) route saeToKme bridgeIDs kmeIDs)
                                                  (msgs \<union> {(kmeID n, sender, KeyResponse keyID val)})"
                      using a_split assms(4) kme_node_trans IoaState Kme msg_split unfolding trans_of_def apply simp
                      unfolding actions_def asig_projections asig_of_def apply simp
                      apply (auto elim: kme_step_GetKeyWithIDE)
                      using GetKeyWithID_IDFound by fast+
                    then show ?thesis
                      using assms(12)[OF _ net_step] IoaState kmes' msg_split a_split Kme store_keyID rec_in_net by presburger
                  next
                    case False
                    then show ?thesis
                    proof (cases "store keyID = None")
                      case True
                      obtain nextKme where nxtKme: "nextKme = route masterSae"
                        by simp
                      then show ?thesis
                      proof (cases "\<exists>keyID2 val2. store keyID2 = Some (Some val2, nextKme, True, None)")
                        case True
                        then obtain keyID20 val20 where prem0: "store keyID20 = Some (Some val20, nextKme, True, None)"
                          by blast
                        then obtain keyID2 val2 where prem: "store keyID2 = Some (Some val2, nextKme, True, None)"
                                                and kn: "kmes' n = IoaState (KmeWaitHop masterSae sender nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
                                                        (msgs \<union> {(kmeID n, nextKme, KMPut (kmeID n) keyID2 (Some (kmeID n)))})"
                          using kme_node_trans Kme msg_split a_split IoaState nxtKme \<open>store keyID = None\<close> unfolding trans_of_def apply auto
                          using Un_commute image_empty image_insert insert_is_Un ioa_state.inject kme_step_GetKeyWithIDE
                           apply (smt (verit, ccfv_SIG) not_None_eq)
                          by (meson GetKeyWithID_IDNotFound)
                        show ?thesis
                          using assms(13)[OF _ net_step] IoaState kmes' kn msg_split a_split Kme prem nxtKme \<open>store keyID = None\<close> rec_in_net
                          by metis
                      next
                        case False
                        then have "kmes' n = kmes n"
                          using kme_node_trans Kme msg_split a_split IoaState nxtKme \<open>store keyID = None\<close> 
                          unfolding trans_of_def apply auto
                          by (smt (verit) kme_step_GetKeyWithIDE option.discI)+
                        then show ?thesis
                          using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
                      qed
                    next
                      case False
                      then have "kmes' n = kmes n"
                        apply(cases "\<exists>st' sent. kme_step enc dec (Kme store route saeToKme bridgeIDs kmeIDs) (Receive sender (kmeID n) (GetKeyWithID host masterSae keyID)) st' sent")
                        using kme_node_trans Kme msg_split a_split IoaState 
                        using \<open>\<nexists>val. store keyID = Some (Some val, saeToKme masterSae, True, Some sender)\<close>
                        unfolding trans_of_def apply auto
                        using kme_step_GetKeyWithIDE[of enc dec store route saeToKme bridgeIDs kmeIDs sender "kmeID n" host masterSae keyID]
                        by auto
                      then show ?thesis
                        using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
                    qed
                  qed
                next
                  case False
                  then show ?thesis
                  proof (cases "\<exists>masterSae keyID keyID2 slaveSae. msg = KMGet masterSae keyID keyID2 slaveSae")
                    case True
                    then obtain masterSae keyID keyID2 slaveSae where msg_split: "msg = KMGet masterSae keyID keyID2 slaveSae"
                      by blast
                    then show ?thesis
                    proof (cases "\<exists>val. store keyID = Some (Some val, saeToKme masterSae, True, Some slaveSae)")
                      case True
                      then obtain val where store_keyID: "store keyID = Some (Some val, saeToKme masterSae, True, Some slaveSae)"
                        by blast
                      then show ?thesis
                      proof (cases "\<exists>val2. store keyID2 = Some (Some val2, sender, True, Some sender)")
                        case True
                        then obtain val2 where store_keyID2: "store keyID2 = Some (Some val2, sender, True, Some sender)"
                          by blast
                        then have "kmes' n = IoaState (Kme (keyStore_remove (keyStore_remove store keyID) keyID2) route saeToKme bridgeIDs kmeIDs)
                                                  (msgs \<union> {(kmeID n, sender, KMKeyResponse keyID2 keyID (enc val val2))})"
                          using a_split assms(4) kme_node_trans IoaState Kme msg_split store_keyID unfolding trans_of_def apply simp
                          unfolding actions_def asig_projections asig_of_def apply simp
                          apply (auto elim: kme_step_GetKeyWithID_RecE)
                          using KMGetKeyWithID_IDFound by meson+
                        then show ?thesis
                          using assms(15)[OF _ net_step] IoaState kmes' msg_split a_split Kme store_keyID store_keyID2 rec_in_net
                          by metis
                      next
                        case False
                        then have "kmes' n = kmes n"
                          using kme_node_trans Kme msg_split a_split IoaState 
                          unfolding trans_of_def apply auto
                          by (smt (verit) kme_step_GetKeyWithID_RecE option.discI)+
                        then show ?thesis
                          using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
                      qed
                    next
                      case False
                      then show ?thesis
                      proof (cases "store keyID = None")
                        case True
                        obtain nextKme where nxtKme: "nextKme = route masterSae"
                          by simp
                        then show ?thesis
                        proof (cases "\<exists>val2. store keyID2 = Some (Some val2, sender, True, Some sender)")
                          case True
                          then obtain val2 where val2_split:"store keyID2 = Some (Some val2, sender, True, Some sender)"
                            by blast
                          then show ?thesis
                          proof (cases "\<exists>keyID3 val3. store keyID3 = Some (Some val3, nextKme, True, None)")
                            case True
                            then obtain keyID30 val30 where prem:"store keyID30 = Some (Some val30, nextKme, True, None)"
                              by blast
                            then obtain keyID3 val3 where prem: "store keyID3 = Some (Some val3, nextKme, True, None)"
                                                and kn: "kmes' n = IoaState (KmeWaitHopRec keyID3 masterSae slaveSae sender nextKme keyID keyID2 store route saeToKme bridgeIDs kmeIDs)
                                                        (msgs \<union> {(kmeID n, nextKme, KMPut (kmeID n) keyID3 (Some (kmeID n)))})"
                              using kme_node_trans Kme msg_split a_split IoaState nxtKme val2_split \<open>store keyID = None\<close> 
                              unfolding trans_of_def apply auto
                              using Un_commute image_empty image_insert insert_is_Un ioa_state.inject kme_step_GetKeyWithID_RecE
                               apply (smt (verit, ccfv_SIG) not_None_eq)
                              using KMGetKeyWithID_IDNotFound by meson
                            then show ?thesis
                              using assms(16)[OF _ net_step] IoaState kmes' kn msg_split a_split Kme prem nxtKme val2_split \<open>store keyID = None\<close> rec_in_net
                              by force
                          next
                            case False
                            then have "kmes' n = kmes n"
                              using kme_node_trans Kme msg_split a_split IoaState nxtKme \<open>store keyID = None\<close> 
                              unfolding trans_of_def apply auto
                              by (smt (verit) kme_step_GetKeyWithID_RecE option.discI)+
                            then show ?thesis
                              using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
                          qed
                        next
                          case False
                          then have "kmes' n = kmes n"
                            using kme_node_trans Kme msg_split a_split IoaState 
                            unfolding trans_of_def apply auto
                            by (smt (verit) kme_step_GetKeyWithID_RecE option.discI)+
                          then show ?thesis
                            using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
                        qed
                      next
                        case False
                        then have "kmes' n = kmes n"
                          using kme_node_trans Kme msg_split a_split IoaState
                          unfolding trans_of_def apply auto
                          using False \<open>\<nexists>val. store keyID = Some (Some val, saeToKme masterSae, True, Some slaveSae)\<close> kme_step_GetKeyWithID_RecE 
                           by (fastforce,meson)
                        then show ?thesis
                          using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
                      qed
                    qed
                  next
                    case False
                    have "\<forall>st' sent. \<not>kme_step enc dec state a st' sent"
                      using a_split kme_step.cases Kme
                        \<open>\<nexists>otherKme keyID keyVal. msg = KMPost otherKme keyID keyVal\<close>
                        \<open>\<nexists>otherKme keyID. msg = KMPut otherKme keyID None\<close>
                        \<open>\<nexists>host slaveSae. msg = GetKey host slaveSae\<close>
                        \<open>\<nexists>otherKme keyID slaveSae. msg = KMPut otherKme keyID (Some slaveSae)\<close>
                        \<open>\<nexists>host masterSae keyID. msg = GetKeyWithID host masterSae keyID\<close>
                        \<open>\<nexists>masterSae keyID keyID2 slaveSae. msg = KMGet masterSae keyID keyID2 slaveSae\<close>
                      apply auto
                      by (cases rule: kme_step.cases) auto
                    then have "kmes' n = kmes n"
                      using kme_node_trans Kme a_split IoaState unfolding trans_of_def by simp
                    then show ?thesis
                      using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
                  qed
                qed
              qed
            qed
          qed
        qed
      next
        case (KmeWaitReserve keyID saeID store route saeToKme bridgeIDs kmeIDs)
        then show ?thesis
        proof (cases "msg = OK")
          case True
          then show ?thesis
          proof(cases "\<exists>val conf res. store keyID = Some (Some val, sender, conf, res)")
            case True
            then obtain val conf res where store_keyID: "store keyID = Some (Some val, sender, conf, res)"
              by blast
            then have "kmes' n = IoaState (Kme (keyStore_remove store keyID) route saeToKme bridgeIDs kmeIDs)
                                          (msgs \<union> {(kmeID n, saeID, KeyResponse keyID val)})"
              using a_split assms(4) kme_node_trans IoaState KmeWaitReserve \<open>msg = OK\<close> store_keyID unfolding trans_of_def apply simp
              unfolding actions_def asig_projections asig_of_def apply simp
              apply (auto elim: kme_step_GetKey_ReservedE)
              using GetKey_Reserved by meson+
            then show ?thesis
              using assms(11)[OF _ net_step] IoaState kmes' \<open>msg = OK\<close> a_split KmeWaitReserve store_keyID store_keyID rec_in_net
              by metis
          next
            case False
            then have "kmes' n = kmes n"
              using kme_node_trans KmeWaitReserve \<open>msg = OK\<close> a_split IoaState
              unfolding trans_of_def apply auto
              using False kme_step_GetKey_ReservedE
              by meson+
            then show ?thesis
              using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
          qed
        next
          case False
          have "\<forall>st' sent. \<not>kme_step enc dec state a st' sent"
            using a_split kme_step.cases KmeWaitReserve \<open>\<not>msg = OK\<close>
            apply auto
            apply (cases rule: kme_step.cases) 
            by force+
          then have "kmes' n = kmes n"
            using kme_node_trans KmeWaitReserve a_split IoaState unfolding trans_of_def by simp
          then show ?thesis
              using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
        qed
      next
        case (KmeWaitHop masterSae slaveSae nextKme keyID encryptionKeyID store route saeToKme bridgeIDs kmeIDs)
        then show ?thesis
        proof(cases "msg = OK")
          case True
          then show ?thesis
          proof(cases "sender = nextKme")
            case True
            then have "kmes' n = IoaState (KmeWaitHop masterSae slaveSae nextKme keyID encryptionKeyID store route saeToKme bridgeIDs kmeIDs)
                                          (msgs \<union> {(kmeID n, nextKme, KMGet masterSae keyID encryptionKeyID slaveSae)})"
              using a_split assms(4) kme_node_trans IoaState KmeWaitHop \<open>msg = OK\<close> unfolding trans_of_def apply simp
              unfolding actions_def asig_projections asig_of_def apply simp
              apply (auto elim: kme_step_GetKeyWithID_IDNotFound_ReservedE)
              using GetKeyWithID_IDNotFound_Reserved by fast
            then show ?thesis
              using assms(14)[OF _ net_step] IoaState kmes' \<open>msg = OK\<close> \<open>sender = nextKme\<close> a_split KmeWaitHop rec_in_net
              by force
          next
            case False
            then have "kmes' n = kmes n"
              using kme_node_trans KmeWaitHop \<open>msg = OK\<close> a_split IoaState
              unfolding trans_of_def apply auto
              using False kme_step_GetKeyWithID_IDNotFound_ReservedE
              by meson+
            then show ?thesis
              using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
          qed
        next
          case False
          then show ?thesis
          proof(cases "\<exists>keyVal'. msg = KMKeyResponse encryptionKeyID keyID keyVal'")
            case True
            then obtain keyVal' where msg_split: "msg = KMKeyResponse encryptionKeyID keyID keyVal'"
              by blast
            then show ?thesis
            proof(cases "\<exists>val2. store encryptionKeyID = Some (Some val2, nextKme, True, None)")
              case True
              then obtain val2 where store:"store encryptionKeyID = Some (Some val2, nextKme, True, None)"
                by blast
              then show ?thesis
              proof(cases "sender = nextKme")
                case True
                then have "kmes' n = IoaState (Kme (keyStore_remove store encryptionKeyID) route saeToKme bridgeIDs kmeIDs)
                                              (msgs \<union> {(kmeID n, slaveSae, KeyResponse keyID (dec keyVal' val2))})"
                  using a_split assms(4) kme_node_trans IoaState KmeWaitHop msg_split store unfolding trans_of_def apply simp
                  unfolding actions_def asig_projections asig_of_def apply simp
                  apply (auto elim: kme_step_GetKeyWithID_IDNotFound_ReturnE)
                  using GetKeyWithID_IDNotFound_Return
                  by fast
                then show ?thesis
                  using assms(19)[OF _ net_step] IoaState kmes' msg_split store \<open>sender = nextKme\<close> a_split KmeWaitHop rec_in_net
                  by force
              next
                case False
                then have "kmes' n = kmes n"
                  using kme_node_trans KmeWaitHop msg_split a_split IoaState
                  unfolding trans_of_def apply auto
                  using False kme_step_GetKeyWithID_IDNotFound_ReturnE
                  by meson+
                then show ?thesis
                  using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
              qed
            next
              case False
              then have "kmes' n = kmes n"
                using kme_node_trans KmeWaitHop msg_split a_split IoaState
                unfolding trans_of_def apply auto
                using False kme_step_GetKeyWithID_IDNotFound_ReturnE
                by meson+
              then show ?thesis
                using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
            qed
          next
            case False
            have "\<forall>st' sent. \<not>kme_step enc dec state a st' sent"
              using a_split kme_step.cases KmeWaitHop \<open>\<not>msg = OK\<close>
                    \<open>\<nexists>keyVal'. msg = KMKeyResponse encryptionKeyID keyID keyVal'\<close>
              apply auto
              by (cases rule: kme_step.cases) auto
            then have "kmes' n = kmes n"
              using kme_node_trans KmeWaitHop a_split IoaState unfolding trans_of_def by simp
            then show ?thesis
              using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
          qed
        qed
      next
        case (KmeWaitHopRec recEncryptionKeyID masterSae slaveSae prevKme nextKme keyID encryptionKeyID store route saeToKme bridgeIDs kmeIDs)
        then show ?thesis
        proof (cases "sender = nextKme")
          case True
          then show ?thesis
          proof (cases "msg = OK")
            case True
            then have "kmes' n = IoaState (KmeWaitHopRec recEncryptionKeyID masterSae slaveSae prevKme nextKme keyID encryptionKeyID store route saeToKme bridgeIDs kmeIDs)
                                          (msgs \<union> {(kmeID n, nextKme, KMGet masterSae keyID recEncryptionKeyID slaveSae)})"
              using a_split assms(4) kme_node_trans IoaState KmeWaitHopRec \<open>msg = OK\<close> \<open>sender = nextKme\<close> unfolding trans_of_def apply simp
              unfolding actions_def asig_projections asig_of_def apply simp
              apply (auto elim: kme_step_KMGetKeyWithID_IDNotFound_ReservedE)
              using KMGetKeyWithID_IDNotFound_Reserved by fast
            then show ?thesis
              using assms(17)[OF _ net_step] IoaState kmes' \<open>msg = OK\<close> \<open>sender = nextKme\<close> a_split KmeWaitHopRec rec_in_net
              by force
          next
            case False
            then show ?thesis
            proof(cases "\<exists>keyVal'. msg = KMKeyResponse recEncryptionKeyID keyID keyVal'")
              case True
              then obtain keyVal' where msg_split: "msg = KMKeyResponse recEncryptionKeyID keyID keyVal'"
                by blast
              then show ?thesis
              proof(cases "\<exists>val2. store encryptionKeyID = Some (Some val2, prevKme, True, Some prevKme)")
                case True
                then obtain val2 where store_val2:"store encryptionKeyID = Some (Some val2, prevKme, True, Some prevKme)"
                  by blast
                then show ?thesis
                proof(cases "\<exists>val3. store recEncryptionKeyID = Some (Some val3, nextKme, True, None)")
                  case True
                  then obtain val3 where store_val3:"store recEncryptionKeyID = Some (Some val3, nextKme, True, None)"
                    by blast
                  then have "kmes' n = IoaState (Kme (keyStore_remove (keyStore_remove store encryptionKeyID) recEncryptionKeyID) route saeToKme bridgeIDs kmeIDs)
                                                (msgs \<union> {(kmeID n, prevKme, KMKeyResponse encryptionKeyID keyID (enc (dec keyVal' val3) val2))})"
                    using a_split assms(4) kme_node_trans IoaState KmeWaitHopRec msg_split \<open>sender = nextKme\<close> store_val2 store_val3
                    unfolding trans_of_def apply simp
                    unfolding actions_def asig_projections asig_of_def apply simp
                    apply (auto elim: kme_step_KMGetKeyWithID_IDNotFound_ReturnE)
                    using KMGetKeyWithID_IDNotFound_Return by meson
                  then show ?thesis 
                  using assms(18)[OF _ net_step] IoaState kmes' msg_split store_val2 store_val3 \<open>sender = nextKme\<close> a_split KmeWaitHopRec rec_in_net
                  by force
                next
                  case False
                  then have "\<forall>st' sent. \<not>kme_step enc dec state a st' sent"
                    using a_split kme_step.cases KmeWaitHopRec \<open>\<not>msg = OK\<close>
                    apply auto
                    by (cases rule: kme_step.cases) auto
                  then have "kmes' n = kmes n"
                    using kme_node_trans KmeWaitHopRec a_split IoaState unfolding trans_of_def by simp
                  then show ?thesis
                    using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
                qed
              next
                case False
                then have "\<forall>st' sent. \<not>kme_step enc dec state a st' sent"
                  using a_split kme_step.cases KmeWaitHopRec \<open>\<not>msg = OK\<close>
                  apply auto
                  by (cases rule: kme_step.cases) auto
                then have "kmes' n = kmes n"
                  using kme_node_trans KmeWaitHopRec a_split IoaState unfolding trans_of_def by simp
                then show ?thesis
                  using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
              qed
            next
              case False
              then have "\<forall>st' sent. \<not>kme_step enc dec state a st' sent"
                using a_split kme_step.cases KmeWaitHopRec \<open>\<not>msg = OK\<close>
                apply auto
                apply (cases rule: kme_step.cases)
                by auto
              then have "kmes' n = kmes n"
                using kme_node_trans KmeWaitHopRec a_split IoaState unfolding trans_of_def by simp
              then show ?thesis
                using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
            qed
          qed
        next
          case False
          then have "\<forall>st' sent. \<not>kme_step enc dec state a st' sent"
            using a_split kme_step.cases KmeWaitHopRec
            apply auto
            apply (cases rule: kme_step.cases)
            by auto
          then have "kmes' n = kmes n"
            using kme_node_trans KmeWaitHopRec a_split IoaState unfolding trans_of_def by simp
          then show ?thesis
            using kmes' assms(20)[OF a_split net_step rec_in_net] by fastforce
        qed
      qed
    qed
  next
    case 2
    then have "a \<in> act network.ioa"
      unfolding actions_def asig_projections asig_of_def by auto
    then have net_trans:"net \<midarrow>a\<midarrow>network.ioa\<rightarrow> net'"
      using sys_trans by force
    obtain rcpt msg where a_split:"a = Send (kmeID n) rcpt msg"
      using 2 by blast
    then have net':"net' = add_msg net (kmeID n) rcpt msg"
      using net_trans unfolding trans_of_def by auto
    then show ?thesis
    proof (cases "kmes n")
      case (IoaState state msgs)
      then have "(kmeID n, rcpt, msg) \<in> msgs"
        using kme_node_trans a_split unfolding trans_of_def by simp
      moreover have "kmes' n = IoaState state (msgs - {(kmeID n, rcpt, msg)})"
        using calculation kme_node_trans a_split IoaState unfolding trans_of_def by simp
      ultimately show ?thesis
        using assms(21) a_split net' IoaState kmes' by presburger
    qed
  qed
qed

end

end