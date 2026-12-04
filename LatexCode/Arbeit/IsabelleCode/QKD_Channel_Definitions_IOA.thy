theory QKD_Channel_Definitions_IOA          
  imports QKD_Channel_IOA
begin

section ‹Fifo\_Channels›

abbreviation add_msg where
  ‹add_msg s sender rcpt m ≡ s((sender, rcpt) := s((sender, rcpt)) @ [m])›

abbreviation rmv_msg where
  ‹rmv_msg s sender rcpt m ≡ s((sender, rcpt) := tl (s((sender, rcpt))))›

abbreviation can_send where
  ‹can_send s sender rcpt m ≡ if s((sender, rcpt)) = [] then False else m = hd (s((sender, rcpt)))›

locale FifoChannel
begin

sublocale Channel
  "λset. []"
  "λs sender rcpt m. add_msg s sender rcpt m"
  "λs sender rcpt m. rmv_msg s sender rcpt m"
  "λs sender rcpt m. can_send s sender rcpt m"
  .

end

end