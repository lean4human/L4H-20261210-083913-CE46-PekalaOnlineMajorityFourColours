-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S0.Certificates.Games.PekalaOnlineMajorityFourColourRefutation

open D5.S0.Certificates.Games.PekalaOnlineMajorityFourColourRefutation

private theorem normalizeAux_eq_upstream (seen s : List Nat) :
    PekalaFourColours.normalizeAux seen s = normalizeAux seen s := by
  induction s generalizing seen with
  | nil => rfl
  | cons c cs ih =>
      simp only [PekalaFourColours.normalizeAux, normalizeAux, ih]

private theorem update_eq_upstream (s : List Nat) (e c : Nat) :
    PekalaFourColours.update s e c = update s e c :=
  normalizeAux_eq_upstream [] (s.set e c)

-- Compare the recursive winning conditions one round at a time.
private theorem wins_to_upstream (n fuel : Nat) (s : List Nat) :
    PekalaFourColours.AlgorithmWinsFor n fuel s → AlgorithmWinsFor n fuel s := by
  induction fuel generalizing s with
  | zero =>
      intro h
      rw [PekalaFourColours.AlgorithmWinsFor] at h
      rw [AlgorithmWinsFor]
      exact h
  | succ fuel ih =>
      intro h
      rw [PekalaFourColours.AlgorithmWinsFor] at h
      rw [AlgorithmWinsFor]
      obtain ⟨hstop, hreply⟩ := h
      refine ⟨hstop, ?_⟩
      intro e hbound hfree
      obtain ⟨c, hc⟩ := hreply e hbound hfree
      refine ⟨c, ?_⟩
      rw [← update_eq_upstream]
      exact ih _ hc

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro targetWins
  unfold wishpool_target_prop at targetWins
  refine result ?_
  unfold claim
  intro n hn
  exact wins_to_upstream n _ _ (targetWins n hn)
