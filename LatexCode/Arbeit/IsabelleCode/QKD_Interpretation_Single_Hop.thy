theory QKD_Interpretation_Single_Hop
  imports QKD_inv_qkd_layer_consistent
          HOL.Bit_Operations
begin

(* 1. Define concrete IDs for 2 nodes and their process types *)
datatype concrete_node = Node1 | Node2

datatype concrete_proc = 
    AppProc concrete_node 
  | KmeProc concrete_node 
  | BridgeProc concrete_node 
  | QkdProc concrete_node

(* 2. Define concrete mappings *)
definition c_nodes :: "concrete_node set" where
  "c_nodes = {Node1, Node2}"

definition c_appID :: "concrete_node ⇒ concrete_proc" where
  "c_appID n = AppProc n"

definition c_kmeID :: "concrete_node ⇒ concrete_proc" where
  "c_kmeID n = KmeProc n"

definition c_bridgeIDs :: "concrete_node ⇒ concrete_proc set" where
  "c_bridgeIDs n = {BridgeProc n}"

(*definition c_qkdID :: "concrete_proc ⇒ concrete_proc" where
  "c_qkdID p = (case p of BridgeProc n ⇒ QkdProc n | _ ⇒ p)"*)

definition c_qkdID :: "concrete_proc ⇒ concrete_proc" where
  "c_qkdID p = (case p of BridgeProc n ⇒ QkdProc n | _ ⇒ QkdProc Node1)"

definition c_isMaster :: "concrete_proc ⇒ bool" where
  "c_isMaster p = (case p of AppProc Node1 ⇒ True | BridgeProc Node1 ⇒ True | _ ⇒ False)"

definition c_appOtherSae :: "concrete_node ⇒ concrete_proc" where
  "c_appOtherSae n = (if n = Node1 then AppProc Node2 else AppProc Node1)"

definition c_bridgeOtherBridge :: "concrete_proc ⇒ concrete_proc" where
  "c_bridgeOtherBridge p = (if p = BridgeProc Node1 then BridgeProc Node2 else BridgeProc Node1)"

definition c_bridgeOtherKme :: "concrete_proc ⇒ concrete_proc" where
  "c_bridgeOtherKme p = (if p = BridgeProc Node1 then KmeProc Node2 else KmeProc Node1)"

definition c_saeToKme :: "concrete_proc ⇒ concrete_proc" where
  "c_saeToKme p = (case p of AppProc n ⇒ KmeProc n | BridgeProc n ⇒ KmeProc n | _ ⇒ p)"

definition c_route :: "concrete_node ⇒ concrete_proc ⇒ concrete_proc" where
  "c_route src dst = c_saeToKme dst"  ― ‹Direct routing for 2 nodes›

definition c_enc :: "int ⇒ int ⇒ int" where "c_enc x y = x + y"
definition c_dec :: "int ⇒ int ⇒ int" where "c_dec x y = x - y"

interpretation SingleHop: QKD_Network
  c_nodes c_appID c_kmeID c_bridgeIDs c_qkdID c_isMaster 
  c_appOtherSae c_bridgeOtherBridge c_bridgeOtherKme c_route c_saeToKme 
  c_enc c_dec
proof
  show "⋀val v1 v2. (c_dec (c_enc val v1) v2 = val) = (v1 = v2)"
    unfolding c_dec_def c_enc_def by fastforce
  show "⋀n. n ∈ c_nodes ⟹ c_bridgeIDs n ≠ {}"
    unfolding c_nodes_def c_bridgeIDs_def by simp
  show "inj_on c_appID c_nodes"
    unfolding c_appID_def c_nodes_def by fast
  show "inj_on c_kmeID c_nodes"
    unfolding c_kmeID_def c_nodes_def by fast
  show "inj_on c_qkdID (⋃ (c_bridgeIDs ` c_nodes))"
    unfolding c_qkdID_def c_bridgeIDs_def c_nodes_def by simp
  show "disjnt (range c_appID) (range c_kmeID) ∧
    disjnt (range c_appID) (⋃ (range c_bridgeIDs)) ∧
    disjnt (range c_appID) (range c_qkdID) ∧
    disjnt (range c_kmeID) (⋃ (range c_bridgeIDs)) ∧
    disjnt (range c_kmeID) (range c_qkdID) ∧ disjnt (⋃ (range c_bridgeIDs)) (range c_qkdID)"
    unfolding c_appID_def c_kmeID_def c_bridgeIDs_def c_qkdID_def disjnt_def apply auto
      apply (metis concrete_proc.distinct(5) concrete_proc.exhaust concrete_proc.simps(17-20))
     apply (metis concrete_proc.distinct(9) concrete_proc.exhaust concrete_proc.simps(17-20))
    by (metis concrete_proc.distinct(11) concrete_proc.exhaust concrete_proc.simps(17-20))
  show "⋀n1 n2. n1 ∈ c_nodes ⟹ n2 ∈ c_nodes ⟹ n1 ≠ n2 ⟹ disjnt (c_bridgeIDs n1) (c_bridgeIDs n2)"
    unfolding c_nodes_def disjnt_def c_bridgeIDs_def by blast
qed

definition apps where
  ‹apps app1 app2 = (λ_. undefined)(Node1 := app1, Node2 := app2)›

definition kmes where
  ‹kmes kme1 kme2 = (λ_. undefined)(Node1 := kme1, Node2 := kme2)›

definition bridges where
  ‹bridges bridge1 bridge2 = (λ_. undefined)((Node1, BridgeProc Node1) := bridge1, (Node2, BridgeProc Node2) := bridge2)›

definition keyStore_init ::"nat ⇀ (int option × concrete_proc × bool × concrete_proc option)"where
  ‹keyStore_init kid = None›

lemma SingleHop_Starts:
  assumes "app1 = IoaState (App True (AppProc Node2) (KmeProc Node1) {}) {}"
    and "app2 = IoaState (App False (AppProc Node1) (KmeProc Node2) {}) {}"
    and "kme1 = IoaState (Kme keyStore_init (c_route Node1) c_saeToKme) {}"
    and "kme2 = IoaState (Kme keyStore_init (c_route Node2) c_saeToKme) {}"
    and "bridge1 = IoaState (Bridge True (BridgeProc Node2) (KmeProc Node2) (QkdProc Node1) (KmeProc Node1)) {}"
    and "bridge2 = IoaState (Bridge False (BridgeProc Node1) (KmeProc Node1) (QkdProc Node2) (KmeProc Node2)) {}"
  shows "(apps app1 app2, kmes kme1 kme2, bridges bridge1 bridge2, QKD {} {}, {}) ∈ starts_of SingleHop.System.ioa"
proof -
  have "apps app1 app2 ∈ starts_of SingleHop.apps.ioa"
    unfolding starts_of_set_ioa apps_def c_nodes_def
    unfolding starts_of_def apply simp
    apply(subst assms(1,2))+
    unfolding c_isMaster_def c_appID_def c_appOtherSae_def c_kmeID_def by simp
  moreover have "kmes kme1 kme2 ∈ starts_of SingleHop.kmes.ioa"
    unfolding starts_of_set_ioa kmes_def c_nodes_def
    unfolding starts_of_def apply simp
    apply(subst assms(3,4))+
    unfolding keyStore_init_def by simp
  moreover have "bridges bridge1 bridge2 ∈ starts_of SingleHop.bridges.ioa"
    unfolding starts_of_set_ioa bridges_def c_nodes_def
    unfolding starts_of_def apply simp
    apply(subst assms(5,6))+
    unfolding c_bridgeIDs_def c_isMaster_def c_bridgeOtherBridge_def 
    unfolding c_bridgeOtherKme_def c_qkdID_def c_kmeID_def by simp
  moreover have "QKD {} {} ∈ starts_of SingleHop.qkd_layer.ioa"
    unfolding starts_of_def by simp
  moreover have "{} ∈ starts_of SingleHop.network.ioa"
    unfolding starts_of_def by simp
  ultimately show ?thesis
    unfolding starts_of_par by force
qed

end