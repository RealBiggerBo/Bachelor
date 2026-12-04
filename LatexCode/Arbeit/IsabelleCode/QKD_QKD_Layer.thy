theory QKD_QKD_Layer
  imports Automata_IOA QKD_Datatypes
begin

inductive qkd_layer_step :: "('keyID, 'keyVal, 'proc) qkd_layer_state ⇒ ('proc, ('keyID, 'keyVal, 'proc) msg) action ⇒ ('keyID, 'keyVal, 'proc) qkd_layer_state ⇒ bool" where
  GetKey_Gen:
  ‹keyID ∉ fst ` ((snd ` gen) ∪ sent) ⟹
   qkd_layer_step (QKD gen sent) 
                  (Receive sender rcpt (GetKey rcpt target))
                  (QKD (gen ∪ {(sender, keyID, keyVal)}) sent)› |
  GetKeyWithID_Reserve: (*NOT YET IN PLANTUML*)
  ‹(keyID, keyVal) ∈ sent ⟹
   qkd_layer_step (QKD gen sent)
                  (Receive sender rcpt (GetKeyWithID rcpt target keyID))
                  (QKD (gen ∪ {(sender, keyID, keyVal)}) (sent - {(keyID, keyVal)}))› |
  Send:
  ‹(rcpt, keyID, keyVal) ∈ gen ⟹ 
   qkd_layer_step (QKD gen sent)
                  (Send sender rcpt (KeyResponse keyID keyVal))
                  (QKD (gen - {(rcpt, keyID, keyVal)}) (sent ∪ {(keyID, keyVal)}))›

locale QKD_Layer_locale =
  fixes qkdIDs :: "'proc set"
begin

definition asig:
  ‹asig = ({Receive sender qkd msg | sender qkd msg. qkd ∈ qkdIDs}, 
           {Send qkd rcpt msg | qkd rcpt msg. qkd ∈ qkdIDs}, 
           {})›

definition layer_trans:
  ‹layer_trans = 
    {(s, a, s') | s a s'. qkd_layer_step s a s' ∧ a ∈ {Receive sender qkd msg | sender qkd msg. qkd ∈ qkdIDs}}
  ∪ {(s, a, s') | s a s'. qkd_layer_step s a s' ∧ a ∈ {Send qkd rcpt msg | qkd rcpt msg. qkd ∈ qkdIDs}}
  ∪ {(s, a, s) | s a. (∀s'. ¬qkd_layer_step s a s') ∧ a ∈ {Receive sender qkd msg | sender qkd msg. qkd ∈ qkdIDs}}›

sublocale IOA
  "(asig, {QKD {} {}}, layer_trans, {}, {})"
proof
  show "is_asig_of (asig, {QKD {} {}}, layer_trans, {}, {})"
    unfolding is_asig_of_def asig_of_def apply simp
    unfolding is_asig_def asig asig_projections by auto
  show "is_starts_of (asig, {QKD {} {}}, layer_trans, {}, {})"
    unfolding is_starts_of_def starts_of_def by simp
  show "is_trans_of (asig, {QKD {} {}}, layer_trans, {}, {})"
    unfolding is_trans_of_def
    unfolding is_trans_of_def trans_of_def layer_trans apply simp
    unfolding actions_def asig_projections asig_of_def asig by auto
  show "input_enabled (asig, {QKD {} {}}, layer_trans, {}, {})"
    unfolding input_enabled_def asig_inputs_def asig_of_def asig apply auto
    unfolding trans_of_def layer_trans apply simp 
    by auto
qed

end

end