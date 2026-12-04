theory QKD_Interpretation_Line_4Hop
  imports QKD_inv_qkd_layer_consistent
          HOL.Bit_Operations
begin

(* 1. Define concrete IDs for 4 nodes and direction-aware process types *)
datatype concrete_node = Node1 | Node2 | Node3 | Node4

datatype concrete_proc = 
    AppProc concrete_node 
  | KmeProc concrete_node 
  | BridgeProc concrete_node concrete_node 
  | QkdProc concrete_node concrete_node

(* 2. Define concrete mappings *)
definition c_nodes :: "concrete_node set" where
  "c_nodes = {Node1, Node2, Node3, Node4}"

definition c_appID :: "concrete_node ⇒ concrete_proc" where
  "c_appID n = AppProc n"

definition c_kmeID :: "concrete_node ⇒ concrete_proc" where
  "c_kmeID n = KmeProc n"

(* Line topology bridge configuration:
   Node1: 1 bridge  -> Node2
   Node2: 2 bridges -> Node1, Node3
   Node3: 2 bridges -> Node2, Node4
   Node4: 1 bridge  -> Node3 *)
definition c_bridgeIDs :: "concrete_node ⇒ concrete_proc set" where
  "c_bridgeIDs n = (case n of
      Node1 ⇒ {BridgeProc Node1 Node2}
    | Node2 ⇒ {BridgeProc Node2 Node1, BridgeProc Node2 Node3}
    | Node3 ⇒ {BridgeProc Node3 Node2, BridgeProc Node3 Node4}
    | Node4 ⇒ {BridgeProc Node4 Node3})"

definition c_qkdID :: "concrete_proc ⇒ concrete_proc" where
  "c_qkdID p = (case p of 
      BridgeProc n1 n2 ⇒ QkdProc n1 n2 
    | _ ⇒ QkdProc Node1 Node2)"

(* Master/Slave assignment per link:
   Node1-Node2: Node1 side is Master
   Node2-Node3: Node2 side is Master
   Node3-Node4: Node3 side is Master
   AppProc Node1 is Master for end-to-end key requests *)
definition c_isMaster :: "concrete_proc ⇒ bool" where
  "c_isMaster p = (case p of 
      AppProc Node1 ⇒ True 
    | BridgeProc Node1 Node2 ⇒ True 
    | BridgeProc Node2 Node3 ⇒ True 
    | BridgeProc Node3 Node4 ⇒ True 
    | _ ⇒ False)"

definition c_appOtherSae :: "concrete_node ⇒ concrete_proc" where
  "c_appOtherSae n = (if n = Node1 then AppProc Node4 else AppProc Node1)"

definition c_bridgeOtherBridge :: "concrete_proc ⇒ concrete_proc" where
  "c_bridgeOtherBridge p = (case p of
      BridgeProc Node1 Node2 ⇒ BridgeProc Node2 Node1
    | BridgeProc Node2 Node1 ⇒ BridgeProc Node1 Node2
    | BridgeProc Node2 Node3 ⇒ BridgeProc Node3 Node2
    | BridgeProc Node3 Node2 ⇒ BridgeProc Node2 Node3
    | BridgeProc Node3 Node4 ⇒ BridgeProc Node4 Node3
    | BridgeProc Node4 Node3 ⇒ BridgeProc Node3 Node4
    | _ ⇒ p)"

definition c_bridgeOtherKme :: "concrete_proc ⇒ concrete_proc" where
  "c_bridgeOtherKme p = (case p of
      BridgeProc Node1 Node2 ⇒ KmeProc Node2
    | BridgeProc Node2 Node1 ⇒ KmeProc Node1
    | BridgeProc Node2 Node3 ⇒ KmeProc Node3
    | BridgeProc Node3 Node2 ⇒ KmeProc Node2
    | BridgeProc Node3 Node4 ⇒ KmeProc Node4
    | BridgeProc Node4 Node3 ⇒ KmeProc Node3
    | _ ⇒ KmeProc Node1)"

(* Routing along the line topology *)
definition c_route :: "concrete_node ⇒ concrete_proc ⇒ concrete_proc" where
  "c_route src dst = (case src of
      Node1 ⇒ KmeProc Node2
    | Node2 ⇒ (if dst = AppProc Node1 then KmeProc Node1 else KmeProc Node3)
    | Node3 ⇒ (if dst = AppProc Node4 then KmeProc Node4 else KmeProc Node2)
    | Node4 ⇒ KmeProc Node3)"

definition c_saeToKme :: "concrete_proc ⇒ concrete_proc" where
  "c_saeToKme p = (case p of 
      AppProc n ⇒ KmeProc n 
    | BridgeProc n1 n2 ⇒ KmeProc n1 
    | _ ⇒ p)"

definition c_enc :: "int ⇒ int ⇒ int" where "c_enc x y = x + y"
definition c_dec :: "int ⇒ int ⇒ int" where "c_dec x y = x - y"

(* 3. Prove locale interpretation *)
interpretation Line4Hop: QKD_Network
  c_nodes c_appID c_kmeID c_bridgeIDs c_qkdID c_isMaster 
  c_appOtherSae c_bridgeOtherBridge c_bridgeOtherKme c_route c_saeToKme 
  c_enc c_dec
proof
  show "⋀val v1 v2. (c_dec (c_enc val v1) v2 = val) = (v1 = v2)"
    unfolding c_dec_def c_enc_def by fastforce
  show "⋀n. n ∈ c_nodes ⟹ c_bridgeIDs n ≠ {}"
    unfolding c_nodes_def c_bridgeIDs_def by (auto split: concrete_node.splits)
  show "inj_on c_appID c_nodes"
    unfolding c_appID_def c_nodes_def by (rule inj_onI, auto split: concrete_node.splits)
  show "inj_on c_kmeID c_nodes"
    unfolding c_kmeID_def c_nodes_def by (rule inj_onI, auto split: concrete_node.splits)
  show "inj_on c_qkdID (⋃ (c_bridgeIDs ` c_nodes))"
    unfolding c_qkdID_def c_bridgeIDs_def c_nodes_def 
    by (rule inj_onI, auto split: concrete_node.splits concrete_proc.splits)
  show "disjnt (range c_appID) (range c_kmeID) ∧
        disjnt (range c_appID) (⋃ (range c_bridgeIDs)) ∧
        disjnt (range c_appID) (range c_qkdID) ∧
        disjnt (range c_kmeID) (⋃ (range c_bridgeIDs)) ∧
        disjnt (range c_kmeID) (range c_qkdID) ∧ 
        disjnt (⋃ (range c_bridgeIDs)) (range c_qkdID)"
    unfolding c_appID_def c_kmeID_def c_bridgeIDs_def c_qkdID_def disjnt_def by (auto split: concrete_node.splits concrete_proc.splits)
  show "⋀n1 n2. n1 ∈ c_nodes ⟹ n2 ∈ c_nodes ⟹ n1 ≠ n2 ⟹ disjnt (c_bridgeIDs n1) (c_bridgeIDs n2)"
    unfolding c_nodes_def disjnt_def c_bridgeIDs_def by (auto split: concrete_node.splits)
qed

(* 4. State initializers and initial system trace state *)
definition apps where
  ‹apps app1 app2 app3 app4 = (λ_. undefined)
    (Node1 := app1, Node2 := app2, Node3 := app3, Node4 := app4)›

definition kmes where
  ‹kmes kme1 kme2 kme3 kme4 = (λ_. undefined)
    (Node1 := kme1, Node2 := kme2, Node3 := kme3, Node4 := kme4)›

definition bridges where
  ‹bridges b1_2 b2_1 b2_3 b3_2 b3_4 b4_3 = (λ_. undefined)
    ((Node1, BridgeProc Node1 Node2) := b1_2,
     (Node2, BridgeProc Node2 Node1) := b2_1,
     (Node2, BridgeProc Node2 Node3) := b2_3,
     (Node3, BridgeProc Node3 Node2) := b3_2,
     (Node3, BridgeProc Node3 Node4) := b3_4,
     (Node4, BridgeProc Node4 Node3) := b4_3)›

definition keyStore_init :: "nat ⇀ (int option × concrete_proc × bool × concrete_proc option)" where
  ‹keyStore_init kid = None›

lemma Line4Hop_Starts:
  assumes "app1 = IoaState (App True (AppProc Node4) (KmeProc Node1) {}) {}"
    and "app2 = IoaState (App False (AppProc Node1) (KmeProc Node2) {}) {}"
    and "app3 = IoaState (App False (AppProc Node1) (KmeProc Node3) {}) {}"
    and "app4 = IoaState (App False (AppProc Node1) (KmeProc Node4) {}) {}"
    and "kme1 = IoaState (Kme keyStore_init (c_route Node1) c_saeToKme (c_bridgeIDs Node1)) {}"
    and "kme2 = IoaState (Kme keyStore_init (c_route Node2) c_saeToKme (c_bridgeIDs Node2)) {}"
    and "kme3 = IoaState (Kme keyStore_init (c_route Node3) c_saeToKme (c_bridgeIDs Node3)) {}"
    and "kme4 = IoaState (Kme keyStore_init (c_route Node4) c_saeToKme (c_bridgeIDs Node4)) {}"
    and "b1_2 = IoaState (Bridge True (BridgeProc Node2 Node1) (KmeProc Node2) (QkdProc Node1 Node2) (KmeProc Node1)) {}"
    and "b2_1 = IoaState (Bridge False (BridgeProc Node1 Node2) (KmeProc Node1) (QkdProc Node2 Node1) (KmeProc Node2)) {}"
    and "b2_3 = IoaState (Bridge True (BridgeProc Node3 Node2) (KmeProc Node3) (QkdProc Node2 Node3) (KmeProc Node2)) {}"
    and "b3_2 = IoaState (Bridge False (BridgeProc Node2 Node3) (KmeProc Node2) (QkdProc Node3 Node2) (KmeProc Node3)) {}"
    and "b3_4 = IoaState (Bridge True (BridgeProc Node4 Node3) (KmeProc Node4) (QkdProc Node3 Node4) (KmeProc Node3)) {}"
    and "b4_3 = IoaState (Bridge False (BridgeProc Node3 Node4) (KmeProc Node3) (QkdProc Node4 Node3) (KmeProc Node4)) {}"
  shows "(apps app1 app2 app3 app4, 
          kmes kme1 kme2 kme3 kme4, 
          bridges b1_2 b2_1 b2_3 b3_2 b3_4 b4_3, 
          QKD {} {}, {}) ∈ starts_of Line4Hop.System.ioa"
proof -
  have "apps app1 app2 app3 app4 ∈ starts_of Line4Hop.apps.ioa"
    unfolding starts_of_set_ioa apps_def c_nodes_def
    unfolding starts_of_def apply simp
    apply(subst assms(1,2,3,4))+
    unfolding c_isMaster_def c_appID_def c_appOtherSae_def c_kmeID_def by simp
  moreover have "kmes kme1 kme2 kme3 kme4 ∈ starts_of Line4Hop.kmes.ioa"
    unfolding starts_of_set_ioa kmes_def c_nodes_def
    unfolding starts_of_def apply simp
    apply(subst assms(5,6,7,8))+
    unfolding keyStore_init_def by simp
  moreover have "bridges b1_2 b2_1 b2_3 b3_2 b3_4 b4_3 ∈ starts_of Line4Hop.bridges.ioa"
    unfolding starts_of_set_ioa bridges_def c_nodes_def
    unfolding starts_of_def apply simp
    apply(subst assms(9,10,11,12,13,14))+
    unfolding c_bridgeIDs_def c_isMaster_def c_bridgeOtherBridge_def 
    unfolding c_bridgeOtherKme_def c_qkdID_def c_kmeID_def by simp
  moreover have "QKD {} {} ∈ starts_of Line4Hop.qkd_layer.ioa"
    unfolding starts_of_def by simp
  moreover have "{} ∈ starts_of Line4Hop.network.ioa"
    unfolding starts_of_def by simp
  ultimately show ?thesis
    unfolding starts_of_par by force
qed

end