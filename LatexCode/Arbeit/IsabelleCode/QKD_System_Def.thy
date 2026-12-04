theory QKD_System_Def
  imports Automata_Set_IOA Automata_Par_IOA 
          Automata_Par_Helpers
          QKD_App 
          QKD_KME 
          QKD_ETSI_Bridge 
          QKD_QKD_Layer
          QKD_Channel_Definitions_IOA
begin

(*
Symmetry of connections: If bridge A connects to bridge B, B must connect to A.
Future assume: bridgeOtherBridge (bridgeOtherBridge b) = b

No self-loops: A bridge doesn't connect to itself.
Future assume: bridgeOtherBridge b ≠ b

Master/Slave pairings: In ETSI QKD, if one side of a link is the Master, the other must be the Slave.
Future assume: isMaster b ⟷ ¬ isMaster (bridgeOtherBridge b)

Closed Network: Bridges only point to other active bridges in the network.
Future assume: b ∈ ⋃(bridgeID  nodes) ⟹ bridgeOtherBridge b ∈ ⋃(bridgeID  nodes)
*)

locale QKD_Network =
  fixes nodes :: "'nodeID set"
    and appID :: "'nodeID ⇒ 'proc"
    and kmeID :: "'nodeID ⇒ 'proc"
    and bridgeIDs :: "'nodeID ⇒ 'proc set"
    and qkdID :: "'proc ⇒ 'proc"
    and isMaster :: "'proc ⇒ bool"
    and appOtherSae :: "'nodeID ⇒ 'proc"
    and bridgeOtherBridge:: "'proc ⇒ 'proc"
    and bridgeOtherKme :: "'proc ⇒ 'proc"
    and route :: "'nodeID ⇒ 'proc ⇒ 'proc"
    and saeToKme :: "'proc ⇒ 'proc"
    and enc :: "'keyVal ⇒ 'keyVal ⇒ 'keyVal"
    and dec :: "'keyVal ⇒ 'keyVal ⇒ 'keyVal"
  assumes cipher_correctness: "⋀val v1 v2. dec (enc val v1) v2 = val ⟷ v1 = v2"
    and bridge_exists: "⋀n. n ∈ nodes ⟹ bridgeIDs n ≠ {}"
    and inj_app: "inj_on appID nodes"
    and inj_kme: "inj_on kmeID nodes"
    and inj_qkd: "inj_on qkdID (⋃(bridgeIDs ` nodes))"
    (* To compose IOAs, output signatures must be disjoint. 
       Ensure component ID ranges do not overlap. *)
    and disjoint_ids: "disjnt (range appID) (range kmeID) ∧
                       disjnt (range appID) (⋃(range bridgeIDs)) ∧
                       disjnt (range appID) (range qkdID) ∧
                       disjnt (range kmeID) (⋃(range bridgeIDs)) ∧
                       disjnt (range kmeID) (range qkdID) ∧
                       disjnt (⋃(range bridgeIDs)) (range qkdID)"
    and disjoint_node_bridges: "⋀n1 n2. ⟦n1 ∈ nodes; n2 ∈ nodes; n1 ≠ n2⟧ ⟹ 
                                   disjnt (bridgeIDs n1) (bridgeIDs n2)"
    and bridgeOtherKme_valid: "range bridgeOtherKme ⊆ kmeID ` nodes"
begin

section SanityChecks

lemma bridge_exists_:
  "⋀n. n ∈ nodes ⟹ (∃id. id ∈ (bridgeIDs n))"
  using bridge_exists by blast

lemma qkd_unique_external_nodes:
  "⋀b1 b2 n1 n2. ⟦n1 ∈ nodes; n2 ∈ nodes; n1 ≠ n2; b1 ∈ (bridgeIDs n1); b2 ∈ (bridgeIDs n2)⟧ ⟹ qkdID b1 ≠ qkdID b2"
  by (smt (verit, best) UnionI disjnt_iff disjoint_node_bridges image_eqI inj_on_contraD inj_qkd)

lemma qkd_unique_internal_nodes: 
  "⋀n b1 b2. ⟦n ∈ nodes; b1 ∈ bridgeIDs n; b2 ∈ bridgeIDs n; b1 ≠ b2⟧ ⟹ qkdID b1 ≠ qkdID b2"
  by (meson UnionI imageI inj_onD inj_qkd)

lemma bridge_determines_node:
  "⋀n1 n2 b. ⟦n1 ∈ nodes; n2 ∈ nodes; b ∈ bridgeIDs n1; b ∈ bridgeIDs n2⟧ ⟹ n1 = n2"
  using disjoint_node_bridges unfolding disjnt_iff by blast

lemma app_neq_bridge:
  "⋀n1 n2 b. b ∈ bridgeIDs n2 ⟹ appID n1 ≠ b"
  using disjoint_ids unfolding disjnt_iff by auto

lemma kme_neq_bridge:
  "⋀n1 n2 b. b ∈ bridgeIDs n2 ⟹ kmeID n1 ≠ b"
  using disjoint_ids unfolding disjnt_iff by auto

lemma bridge_qkd_bij:
  "bij_betw qkdID (⋃(bridgeIDs ` nodes)) (qkdID ` (⋃(bridgeIDs ` nodes)))"
  unfolding bij_betw_def using inj_qkd by auto

section BaseNodes

sublocale app: App_locale "appID n" "isMaster (appID n)" "appOtherSae n" "kmeID n"
  for n .

sublocale kme: Kme_locale "kmeID n" "route n" "saeToKme" "bridgeIDs n" "kmeID ` nodes" "enc" "dec"
  for n
proof
  show "⋀val v1 v2. (dec (enc val v1) v2 = val) = (v1 = v2)"
    using cipher_correctness by simp
qed

sublocale bridge: ETSI_Bridge_locale "bridgeID" "isMaster bridgeID" "bridgeOtherBridge bridgeID" "bridgeOtherKme bridgeID" "qkdID bridgeID" "kmeID n"
  for bridgeID n .

sublocale qkd_layer: QKD_Layer_locale "qkdID ` (⋃(bridgeIDs ` nodes))" .

sublocale network: FifoChannel .

section ‹Set\_Compositions›

sublocale apps: Set_IOA
  "nodes"
  "λnodeID. app.ioa nodeID"
proof
  show "pairwise_compatible nodes app.ioa"
    unfolding pairwise_compatible_def compatible_def asig_projections asig_of_def
    using inj_app 
    unfolding inj_on_def by (simp;fast)
  show "⋀i. i ∈ nodes ⟹ Automata.IOA (app.ioa i)"
    using app.is_ioa by fast
qed

sublocale kmes: Set_IOA
  "nodes"
  "λnodeID. kme.ioa nodeID"
proof
  show "pairwise_compatible nodes kme.ioa"
    unfolding pairwise_compatible_def compatible_def asig_projections asig_of_def
    using inj_kme 
    unfolding inj_on_def by (simp;fast)
  show "⋀i. i ∈ nodes ⟹ Automata.IOA (kme.ioa i)"
    using kme.is_ioa by fast
qed

sublocale bridges: Set_IOA
  "Sigma nodes bridgeIDs"
  "λ(nodeID, bridgeID). bridge.ioa bridgeID nodeID"
proof
  show "pairwise_compatible (Sigma nodes bridgeIDs) (λ(nodeID, bridgeID). bridge.ioa bridgeID nodeID)"
    unfolding pairwise_compatible_def compatible_def asig_projections asig_of_def apply auto
    using disjoint_node_bridges unfolding disjnt_iff by metis
  show "⋀i. i ∈ Sigma nodes bridgeIDs ⟹ Automata.IOA (case i of (nodeID, bridgeID) ⇒ bridge.ioa bridgeID nodeID)"
    using bridge.is_ioa by fast
qed

section ParCompositions

sublocale qkd_layer_network: Par_IOA
  "qkd_layer.ioa"
  "network.ioa"
proof
  show "compatible qkd_layer.ioa network.ioa"
    unfolding compatible_def asig_projections asig_of_def QKD_Layer_locale.asig by auto
qed

sublocale bridges_qkd_layer_network: Par_IOA
  "bridges.ioa"
  "qkd_layer_network.ioa"
proof
  show "compatible bridges.ioa qkd_layer_network.ioa"
    apply (subst compatibleParR)
    unfolding compatible_def
    unfolding outputs_of_set_ioa internals_of_set_ioa actions_of_set_ioa inputs_of_set_ioa
    unfolding asig_projections asig_of_def qkd_layer.asig apply (simp split: if_splits)
    apply auto
    by (meson UnionI disjnt_iff disjoint_ids rangeI)
qed

sublocale kmes_bridges_qkd_layer_network: Par_IOA
  "kmes.ioa"
  "bridges_qkd_layer_network.ioa"
proof
  show "compatible kmes.ioa bridges_qkd_layer_network.ioa"
    apply (subst compatibleParR)+
    unfolding compatible_def
    unfolding outputs_of_set_ioa internals_of_set_ioa actions_of_set_ioa inputs_of_set_ioa
    unfolding asig_projections asig_of_def qkd_layer.asig apply (simp split: if_splits)
    apply auto
    using kme_neq_bridge apply auto[1]
    by (metis disjnt_iff disjoint_ids rangeI)
qed

sublocale System: Par_IOA
  "apps.ioa"
  "kmes_bridges_qkd_layer_network.ioa"
proof
  show "compatible apps.ioa kmes_bridges_qkd_layer_network.ioa"
    apply (subst compatibleParR)+
    unfolding compatible_def
    unfolding outputs_of_set_ioa internals_of_set_ioa actions_of_set_ioa inputs_of_set_ioa
    unfolding asig_projections asig_of_def qkd_layer.asig apply (simp split: if_splits)
    apply auto
      apply (metis disjnt_iff disjoint_ids rangeI)
    using app_neq_bridge apply auto[1]
    by (metis disjnt_iff disjoint_ids rangeI)
qed

end

end