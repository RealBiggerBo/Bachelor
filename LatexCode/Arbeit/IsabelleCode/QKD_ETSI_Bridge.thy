theory QKD_ETSI_Bridge
  imports QKD_Network_IOA
begin

inductive bridge_step :: "'proc bridge_state ⇒ ('proc, ('keyID, 'keyVal, 'proc) msg) action ⇒ 'proc bridge_state ⇒ ('proc × ('keyID, 'keyVal, 'proc) msg) set ⇒ bool" where
  Tick_GetKey:
  ‹bridge_step (Bridge True bridge otherKme qkd kme) 
               (TimerTick pid)
               (Bridge True bridge otherKme qkd kme) 
               {(qkd, GetKey qkd otherKme)}› |
  Master_KeyResponse:
  ‹bridge_step (Bridge True bridge otherKme qkd kme)
               (Receive qkd rcpt (KeyResponse keyID keyVal))
               (Bridge True bridge otherKme qkd kme)
               {(kme, KMPost otherKme keyID keyVal), (bridge, BridgeIDRelay keyID)}› |
  Slave_GetKeyWithID:
  ‹bridge_step (Bridge False bridge otherKme qkd kme) 
               (Receive bridge rcpt (BridgeIDRelay keyID))
               (Bridge False bridge otherKme qkd kme)
               {(qkd, GetKeyWithID qkd otherKme keyID)}› |
  Slave_KeyResponse:
  ‹bridge_step (Bridge False bridge otherKme qkd kme) 
               (Receive qkd rcpt (KeyResponse keyID keyVal))
               (Bridge False bridge otherKme qkd kme)
               {(kme, KMPost otherKme keyID keyVal)}›

locale ETSI_Bridge_locale =
  fixes bridgeID :: 'proc
    and isMaster :: bool
    and bridge :: 'proc
    and otherKme :: 'proc
    and qkd :: 'proc
    and kme :: 'proc
begin

sublocale Network_IOA
  bridgeID
  "if isMaster then {TimerTick bridgeID} else {}"
  "Bridge isMaster bridge otherKme qkd kme"
  bridge_step
proof
  show "∀rcpt msg. Send bridgeID rcpt msg ∉ (if isMaster then {TimerTick bridgeID} else {})"
    by auto
qed

end

end