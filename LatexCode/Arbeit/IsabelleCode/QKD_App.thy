theory QKD_App
  imports QKD_Network_IOA
begin

inductive app_step :: "('keyID, 'keyVal, 'proc) app_state ⇒ ('proc, ('keyID, 'keyVal, 'proc) msg) action ⇒ ('keyID, 'keyVal, 'proc) app_state ⇒ ('proc × ('keyID, 'keyVal, 'proc) msg) set ⇒ bool" where
  Master_GetKey:
  ‹app_step (App True sae kme keys)
            (RequestKey pid)              
            (App True sae kme keys)
            {(kme, GetKey kme sae)}› |
  Master_KeyResponse:
  ‹app_step (App True sae kme keys)
            (Receive kme rcpt (KeyResponse keyID keyVal))
            (App True sae kme (keys ∪ {(keyID, keyVal)}))
            {(sae, AppIDRelay keyID)}› |
  Slave_GetKey:
  ‹app_step (App False sae kme keys)
            (Receive sender rcpt (AppIDRelay keyID))
            (App False sae kme keys)
            {(kme, GetKeyWithID kme sae keyID)}› |
  Slave_KeyResponse:
  ‹app_step (App False sae kme keys)
            (Receive kme rcpt (KeyResponse keyID keyVal))
            (App False sae kme (keys ∪ {(keyID, keyVal)}))
            {}›

locale App_locale =
  fixes appID :: 'proc
    and isMaster :: bool
    and otherSae :: 'proc
    and kme :: 'proc
begin

sublocale Network_IOA
  appID
  "if isMaster then {RequestKey appID} else {}"
  "App isMaster otherSae kme {}"
  app_step
proof
  show "∀rcpt msg. Send appID rcpt msg ∉ (if isMaster then {RequestKey appID} else {})"
    by auto
qed

end

end