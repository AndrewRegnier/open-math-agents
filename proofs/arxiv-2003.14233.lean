import OMAStatements.S_arxiv_2003_14233

open Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14233.main := by
  intro G grundy bchrom
  classical
  constructor
  · rintro ⟨f, hf⟩ s hs
    rw [tendsto_atTop]
    intro k
    let M := (Finset.range k).sup f
    filter_upwards [tendsto_atTop.1 hs (M + 1)] with n hn
    by_contra! h
    have hsup : f (bchrom (s n)) ≤ M := Finset.le_sup (Finset.mem_range.2 h)
    have := hf (s n)
    omega
  · intro h
    have hb (k : ℕ) : ∃ m, ∀ g, bchrom g = k → grundy g ≤ m := by
      by_contra! H
      choose s hs using H
      have ht := tendsto_atTop.1 (h s (tendsto_atTop_mono (fun n => (hs n).2.le) tendsto_id)) (k + 1)
      obtain ⟨n, hn⟩ := ht.exists
      rw [(hs n).1] at hn
      omega
    choose f hf using hb
    exact ⟨f, fun g => hf _ g rfl⟩
