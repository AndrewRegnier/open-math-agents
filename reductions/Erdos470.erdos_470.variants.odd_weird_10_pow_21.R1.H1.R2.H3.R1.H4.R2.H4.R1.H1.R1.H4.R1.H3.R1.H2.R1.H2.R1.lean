import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (311, 1, false)] 313 5 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (∀ x ∈ ys.head?, x.1 < 615) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (5, 1, true), (7, 1, true)] 313 6 (10 ^ 21)

def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (5, 1, true), (7, 1, true)] 615 6 (10 ^ 21)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h311 hmiddle hhigh xs ys hm hp n hlt hw hproper
  cases ys with
  | nil => have hlen := hm.2.2; simp at hlen
  | cons y ys =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hs, ht, hlen⟩ := hm
    obtain ⟨hlo, htwo, hprime, hodd, he, htail⟩ := ht
    have hlo' : 309 ≤ p := hlo
    by_cases hsmall : p < 313
    · have hidx : p - 309 < 4 := by omega
      have hvalue : 309 + (p - 309) = p := by omega
      have hpossible : ∀ i : Fin 4, (309 + i.val).Prime →
          Odd (309 + i.val) → 309 + i.val = 311 := by decide +kernel
      have h311eq : p = 311 := by
        simpa only [hvalue] using hpossible ⟨p - 309, hidx⟩
          (hvalue.symm ▸ hprime) (hvalue.symm ▸ hodd)
      subst p
      have happ : xs ++ ((311, e) :: ys) = (xs ++ [(311, e)]) ++ ys := by simp
      dsimp only [n] at hlt hw hproper
      rw [happ] at hp hlt hw hproper
      have hlength : ys.length = 5 := by simpa using hlen
      exact h311 (xs ++ [(311, e)]) ys
        ⟨List.rel_append hs (.cons ⟨hprime, rfl, he, by simp⟩ .nil), htail, hlength⟩
        hp hlt hw hproper
    · by_cases hmid : p < 615
      · exact hmiddle xs ((p, e) :: ys) (by simpa using hmid)
          ⟨hs, ⟨by omega, htwo, hprime, hodd, he, htail⟩, hlen⟩ hp hlt hw hproper
      · exact hhigh xs ((p, e) :: ys)
          ⟨hs, ⟨by omega, htwo, hprime, hodd, he, htail⟩, hlen⟩ hp hlt hw hproper

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
