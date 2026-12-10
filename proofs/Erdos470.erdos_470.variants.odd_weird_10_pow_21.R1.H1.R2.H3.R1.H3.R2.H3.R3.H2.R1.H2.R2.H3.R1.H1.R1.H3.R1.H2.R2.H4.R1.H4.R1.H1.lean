import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R2_H4_R1_H4_R1
import Mathlib
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | _ + 1, [] => []
  | _ + 1, [d] => [d]
  | fuel + 1, ds =>
    let (lo, hi) := ds.splitAt (ds.length / 2)
    mergeDivisors ds.length (sortDivisors fuel lo) (sortDivisors fuel hi)

private def divisorLayers (p : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ
  | 0, w => ds.map (· * w)
  | e + 1, w =>
    let scale := ds.map (· * w)
    let rest := divisorLayers p ds e (w * p)
    mergeDivisors (ds.length * (e + 2)) scale rest

def sortedDivisors : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => divisorLayers p (sortedDivisors fs) e 1

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

private def readPackedBytes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, v, tail => (List.range n).foldr (fun i acc => ((v >>> (8 * i)) % 256) :: acc) tail
  | fuel + 1, n, v, tail =>
    if n ≤ 8 then readPackedBytes 0 n v tail
    else
      let mid := n / 2
      let bits := 8 * mid
      readPackedBytes fuel mid (v % (1 <<< bits))
        (readPackedBytes fuel (n - mid) (v >>> bits) tail)

def bytesFromNat (n v : ℕ) : List ℕ := readPackedBytes 16 n v []

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

end OddWeirdSubproblems

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime

namespace OddWeirdRepeatedFinal

theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
  omega

theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩

theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal

namespace OddWeirdPowerLayers

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in

theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
    simp [f]

  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Nat.sub_add_cancel hs.le
  have hdiff {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have hmul := congrArg (· * r) hδ
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have hxp := hdiff hp
  have hyq := hdiff hq
  have hx : x + s = δ * p := Nat.sub_add_cancel hxp.le
  have hy : y + s = δ * q := Nat.sub_add_cancel hyq.le
  have hmain : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Nat.sub_pos_of_lt hs, Nat.sub_pos_of_lt hxp, Nat.sub_pos_of_lt hyq, by omega⟩

theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdefp : (u * p).Deficient) (hdefq : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, factor hp hup, primeSum hq] at he
  obtain ⟨hδ, hx, hy, hxy⟩ :=
    twoTail_factorization (reduced hp hup hdefp) (reduced hq huq hdefq) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at hxy
  have hxs : x + s = δ * p := Nat.sub_add_cancel (Nat.lt_of_sub_pos hx).le
  have hys : y + s = δ * q := Nat.sub_add_cancel (Nat.lt_of_sub_pos hy).le
  refine ⟨hδ, hx, hxy ▸ Nat.mul_pos hx hy, ⟨y, hxy.symm⟩, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.mul_le_mul_left δ hpq.le) s)
  · rw [hxs, Nat.mul_comm δ p, Nat.mul_div_cancel _ hδ]
  · rw [← hxy, Nat.mul_comm x y, Nat.mul_div_cancel _ hx, hys, Nat.mul_comm δ q,
      Nat.mul_div_cancel _ hδ]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, hup.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Nat.sub_add_cancel hs
  have hx := Nat.sub_add_cancel hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := Nat.gcd_dvd_left _ _
  have hσ : M ∣ s := Nat.gcd_dvd_right _ _
  have h2u : M ∣ 2 * u := Nat.sub_add_cancel hs ▸ Nat.dvd_add hd hσ
  have h2n : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (h2u.trans (dvd_mul_right _ p)).trans (dvd_mul_right _ q)
  have hσn : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (dvd_mul_right _ (p + 1))).trans (dvd_mul_right _ (q + 1))
  have hE : M ∣ E := by
    have hsub := Nat.dvd_sub hσn h2n
    rwa [he, Nat.add_sub_cancel_left] at hsub
  refine ⟨Nat.mod_eq_zero_of_dvd hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hgap : p + 2 ≤ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdp : (u * p).Deficient) (hdq : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (hepos : 0 < E) (hsize : u * p * q < B)
    (hcert : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have hp' : H + 1 ≤ p := h
  rcases hcert with hs | hf
  · exact hsize.not_ge (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
      ((Nat.add_le_add_right hp' 2).trans hgap)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, hsq, _, _⟩ := twoTail_dvd_of_excess hp hq hpq hup huq hdp hdq he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left D hp') s
    have hle := hf.trans ((Nat.mul_le_mul hx hx).trans hsq)
    have hDE : 0 < D * E := Nat.mul_pos hD hepos
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at hle
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (hlo : L ≤ p) (hpq : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (hsize : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (hcert : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases hcert with hsiz | hr
  · exact hsize.not_ge (hsiz.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have hy0 : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Nat.mul_le_mul_left D (hlo.trans hpq.le))
    have hD : D + s = 2 * u := Nat.sub_add_cancel hs
    have hx : x + s = D * L := Nat.sub_add_cancel hL.le
    have hy : y + s = D * q := Nat.sub_add_cancel hy0
    have hcross := hr.trans (Nat.mul_le_mul_left x hq)
    change s * (L + 1) ≤ x * q at hcross
    have hleft : s * (q + 1) ≤ y * L := by
      zify at hcross hx hy ⊢
      linear_combination hcross + (q : ℤ) * hx - (L : ℤ) * hy
    have hright : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have hmono := Nat.mul_le_mul_left y hlo
    omega

theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (huo : Odd u) (hpo : Odd p) (hqo : Odd q)
    (hdefp : (u * p).Deficient) (hC : C ≤ u * p * q)
    (hcover : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (hlow : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at hcover
  have ha : n < T := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq hpq hup huq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hdef : s * (p + 1) < 2 * (u * p) := by
    have hsum := hup.sum_divisors_mul
    have hpp : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at hsum
    rw [hpp, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at hdefp
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h.le
    rw [Nat.mul_add] at hdef
    nlinarith
  have hpD : s ≤ D * p := by
    have hh := congrArg (· * p) (Nat.sub_add_cancel hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at hdef
    nlinarith
  have hsubset : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · obtain ⟨hmod, h4⟩ := twoTail_excess_congruences hs huo hpo hqo he
      rcases hlow E hE hEC hmod h4 with ⟨t, ht, hsum⟩ | hrem
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), hsum⟩
      · exact (hrem (Nat.mod_eq_zero_of_dvd (twoTail_excess_affine hs hpD he))).elim
    · exact hcover E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, hsum⟩ := hsubset
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at hdiff
  dsimp [E] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter fun E => decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all fun E =>
    (List.range ((H - L) / 2 + 1)).all fun i =>
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q) (hp : 0 < p)
    (hhead : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (hsize : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (htail : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have hsum : T + u = s := Nat.sub_add_cancel hs
  have hmul := congrArg (· * p) hsum
  rw [Nat.add_mul] at hmul
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have hhead' : p * G + 2 * C ≤ T + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hpHi) _).trans hhead
  have hsize' : u + 2 * C ≤ (p + 1) * T + 1 :=
    hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.succ_le_succ hpLo)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at htail
  have htail' : q * G + 2 * C ≤ p * T + s + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hqHi) _).trans
      (htail.trans (by
        have hm := Nat.mul_le_mul_right T hpLo
        omega))
  let loss := 2 * C - 1
  have hLoss : loss + 1 = 2 * C := by dsimp [loss]; omega
  have hsizeLoss : u + loss ≤ (p + 1) * T := by omega
  have hscaled := Nat.mul_le_mul_left p hsizeLoss
  rw [Nat.mul_add, Nat.mul_comm p u] at hscaled
  have hLossScaled := Nat.le_mul_of_pos_left loss hp
  have hqSize : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have hstep : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Nat.mul_le_mul (Nat.succ_le_succ hpq.le) (Nat.le_add_right _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨hhead', hsize'⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨htail', hqSize⟩

theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (hpLo : L ≤ p) (hpHi : p ≤ H)
    (hok : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E hEC hmod h4
  by_cases hbit : (subsetBits seed).testBit E = true
  · exact Or.inl hbit
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, hEC, hmod, h4, hbit]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have himem : i ∈ List.range ((H - L) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at hok
  have check := List.all_eq_true.mp (List.all_eq_true.mp hok E hE) i himem
  exact of_decide_eq_true (by simpa only [hi] using check)

theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (hcore : PrimeCoordinates b.minimum)
    (hfull : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (hup : (number b.minimum).Coprime p) (huq : (number b.minimum).Coprime q)
    (huo : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q)
    (hdefp : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG hCu hCT hhead hsize htail hdata hdense hknown hrem
  have hsum := properSum_of_validCoordinates hcore
  have hs : u ≤ s := by
    have hs' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq hcore] at hs'
    change s = _ at hs'
    omega
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hcore hdata hCT hC hG hdense hknown
  have hCT' : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((List.take_append_drop k b.minimum).symm ▸ hcore :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have hdvd : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← List.take_append_drop k b.minimum, number_append]
      exact dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd (number_pos hcore.1) hdvd
    have hsmall := properSum_of_validCoordinates hp
    exact (hsmall.symm ▸ hCT).trans (sum_le_sum_of_subset hsub)
  have hd := (lowDensityOk_sound hnd hdense).mono hseed
  have hpqLift := liftPairOk_of_endpoints hC hs hpLo hpHi hqHi hpq hp.pos hhead hsize htail
  have hfullCover := knownTailLiftOk_sound hfull hC hG hCT' hd
    (hsum.symm ▸ hcover) hpqLift
  have hnum : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [hnum] at hfullCover
  apply twoTail_not_weird_of_filtered_band hp hq hpq hup huq huo hpo hqo hdefp
    (hCu.trans ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)))
    hfullCover
  dsimp only
  rw [← divisorSum_eq hcore]
  intro E hE hEC hM h4
  rcases twoTailRemaindersOk_sound hL hpo hpLo hpHi hrem E hEC hM h4 with hbit | hn
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · exact Or.inr hn

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (hodd : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [max_eq_right h] using nextThreshold_odd b
  · simpa only [max_eq_left h] using hodd

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p hstart hlt hp hpo
  let b : Box := ⟨ss, start, 2⟩
  have hthreshold : p < nextThreshold b := by
    by_contra! hn
    have hbase : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [max_eq_right hh] using nextThreshold_odd b
      · simpa only [max_eq_left hh] using hodd
    exact hlt.not_ge (firstAllowedOdd_le_prime hbase hpo hp (max_le hstart hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have hbound := threshold_odd_product_le hpo hthreshold hdef
  have heq := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at hbound
  change ((2 * m - s) + s) * p = (2 * m) * p at heq
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at heq
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (hpq : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (hmin : low ≤ p * q)
    (hbound : B ≤ u * low * L) (hsize : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have hlo : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      hbound.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left u hmin))
  have hpp : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp ha
  have hqq : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hq he
  constructor
  · by_contra! h
    have hp2 : p * p ≤ p ^ a := by
      simpa only [pow_two] using Nat.pow_le_pow_right hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ hL).trans hp2)) hqq
    exact hsize.not_ge (hlo.trans hh)
  · by_contra! h
    have hq2 : q * q ≤ q ^ e := by
      simpa only [pow_two] using Nat.pow_le_pow_right hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpp)
        ((Nat.mul_le_mul_left _ (hL.trans (by omega : p ≤ q))).trans hq2)
    exact hsize.not_ge (hlo.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hok : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at hok
  split at hok
  · exact closeBelow_of_ranked_minimum_ge hodd ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨huo, hL, hforce, hheadCut⟩, hf⟩, hband⟩ := hok
  intro xs ys ⟨hfit, ht, hlen⟩ hv hsize hw hprim
  have hxs : xs = b.minimum := bandCoordinates_eq_of_fixed hfit hf
  subst xs
  have hyLen := hlen.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at hyLen
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at hyLen
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨hpLo, hp3, hp, hpo, ha, hpq, hq3, hq, hqo, he, _⟩ := ht
  have hnum : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [hnum] at hsize hw hprim
  have hfloor : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have ht' : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨hpLo, hp3, hp, hpo, by decide, hpq, hq3, hq, hqo, by decide, trivial⟩
    have h := tailPrimeFloor_product_le hodd ht' (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one hpLo hpq hp.pos hq.pos ha he hfloor hforce hsize
  simp only [pow_one] at hsize hw hprim
  have hpq' : p < q := by omega
  have hvCore := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq hvCore
  have hu : 0 < u := number_pos hvCore.1
  have hxsCoprime {r : ℕ} (hr : r.Prime) (hmem : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr hvCore.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (r, 1) hmem).ne.symm
  have hup := hxsCoprime hp (by simp)
  have huq := hxsCoprime hq (by simp)
  have hdefp : (u * p).Deficient := by
    apply hprim
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hp.pos) hq.one_lt⟩
  have hdefq : (u * q).Deficient := by
    apply hprim
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have hpos : 0 < E := Nat.sub_pos_of_lt ha
  have hexcess : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hpHi : p ≤ H := twoTail_head_le_of_certificate hp hq hpq' hpq hup huq hdefp hdefq
    hexcess hpos hsize (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at hband
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
  obtain ⟨⟨⟨⟨⟨hC, hG, hCu, hCT, hhead, hsizeLift, htail, htailCut⟩,
    hdata⟩, hdens⟩, hknown⟩, hrem⟩ := hband
  have hexcess' : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq hpq' hup huq]
    exact hexcess
  have hqHi := twoTail_larger_le_of_certificate hpLo hpq' hdef.le hL hpos hsize hexcess' htailCut
  exact twoTail_no_weird_of_prefix_band hvCore hv hup huq huo hodd hp hq hpo hqo
    hpLo hpHi hqHi hpq' hdefp
    hC hG hCu hCT hhead hsizeLift htail hdata hdens hknown hrem hw

def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hok : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hdef⟩, hcheck⟩ := hok
  apply closeBelow_twoTailStart hr hodd hdef
  have h2 : 1 < twoTailStart b :=
    hnext.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd hodd
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ hcheck
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using hdef

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact twoTailBandOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

def checkTwoTailBandBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (twoTailPruning B)

theorem checkTwoTailBandBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkTwoTailBandBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq] <;> rfl

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_11Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,1,true⟩],1861,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2134 0xec52b97098613eafa919f8d098288fc99e306cea8db8aaf0380d8a9b3a101e6e898ebc778f3c3ef9936faaabe9720fcccd8c10afeeef2eb0abbccaed509dba0a4d303bec48fc7039eb5b6f101bfafbdc37182f7d93b99f5c75a000501d80192da9f03000e01d801bac760e1ef2bddc51edb9b12def90c9bd1069fd314000501d8018b01000601d801210ec503001a01d801bb01010000030603010301182a075f100927150308010112000000010301110717310b350502020c28000a11fc010ecb2b9d09860985e59df28d06d185fca9810381f789fbaf01e7c7b996e979a5b6aab7379181b699218a9aba8f0b83b3be850abff598bb09dfa1ad9d03bffcb2e9039fe0b9df01bffebaad71b1c9f73bb2ace953000501af0199af9103000d01af0194f7e960e1ef2befcb1edb9b12e6d70c9bd106a29d02e5b101dae51b000801af01cb01001a01af01b30101000010af02000ecf2ba109860988a2df82a906d2eee7e88d0382e0f580e301e886f9b3d579c6d7fccb37a090dbc52193a3d0c30b86b6c5c10ac2e5deff09e1f7b2f903c0f79fd503a0d2bbd301c0b38dc971d0d68b3bc2d1d55c000501ac019de7dd03000e01ac01a0d560e1ef2bfbcf1edb9b12ebeb0c9bd106a3f914000501ac01a101000801ac01cf01001a01ac01ae01000606fe01d12ba309860989c1bfcab706d3e39dc7d3038395eac3bd01e8a6d9c28b79d7a8e5d537a7d8ae9b2197e89bdd0b87f8899f0ac49e82a109e3a2b5e703c1b4d68b03a18bbccd01c0cdb79771e09c953bcae48b52000501c501a0848303000e01c501b58b60e1ef2c81d11edb9b12eeb50c9bd106a4e714000501c501bf01000801c501d101001a01c501ab010100001318260a16011812070c080201020e1400070dd00110a702000ed52ba70986098bff80dad306d5cc8986df0383ffd5c8f101e8e699def779f8cab7e937b6e7d3c721a0f1b2910b8afb90db0ac78ec8e509e5f8bbc303c2afc2f703a1fdbec101c1828ab371ffa8a93bdb88f757000501af01a4bccf03000e01af01ddf760e1ef2c8dd51edb9b12f3c90e000a01af01dbfb02000801af01d501001a01af01a601000501af01a502000ed72ba90986098d9de1a2e106d6c0bee6a50384b4cb8bcb01e985f9edad7a899ba0f337beafa69d21a5b5fdab0b8cbcd4b90ac8c6ec8709e7a3beb103c2ecf9ad03a2b6bfbb01c19cb481728eeeb33be39bad56000501af01a6d8f503000d01af0195f2ad60e1ef2c93d71edb9b12f6930f000a01af01dc9902000801af01d701001a01af01a401000501af019902000ee12bb309860993b7c48ba706db86cbc4830386bd96d98d01eaa4dab5bb7adcafaea537e495c3cb21bc8cf5ad0b9484a78f0acfe09cb109edfaccd703c5a089bb03a4d3c49d01c2a0848772dccce552000901af01b1e6b303000d01af0196d8bb60e1ef2cb1e11edb9b1383850f000a01af01ddaf02000801af01e101001a01af019801020000108b02000eed2bbf0986099af087bbfb06e0c18e81a70388fad7e9a901ebe39b8bff7bc094a4e13891c3b3cf21d7a8b8c90b9d8dbdc30ad8b1effd09f5fcddeb03c890cfff03a7a9c9f901c3bdfddb73b9f1a158000901ac01bf909708a8b4c507000901ac0197d2ff60e1ef2cd5ed1edb9b1392c10c9bd112000701ac01dee302000801ac01ed01001a01ac018a01000503fe010ef32bc50986099ecca994a506e39eaf9ff9038a99b8b1b701ecc2bbb7a17bf286dfff38a89aabd121e4f69a970ba1d288dd0adcdad9e309f9fde6b503c9c8f3a103a8d4cce701c48cfac573e8c3bf4f000901a901c5e58908a8f1e707000a01a90190a160e1ef2ce7f31edb9b139a9f0c9cab11000701a901dfbd02000601a901200ef303001901a901108302000503f801fd02000ef92bcb098606e5fbd0becb038bb898f9c501eda1dbe2c37ca3f99b9d38bef1a3d321f2c3fbe50ba696d3f70ae183c3c909fdfeeeff03cb8196c303a9ffcfd501c4dbf7af749795dd4c000901a901ccb9fb08ac9ed507000901a90198cdc360e1ef2cf9f91edb9b13a1fd0ca1a112000701a901e09702000701a9010ef902001a01a901fc010200000fe902000f8b2bdd098606ee93b49ac1038f94bad1ef01efbfbce4a97db9d0ccf73982f68bd9229bada0cf0bb3e4b5c50aedfe80fb0a8a8288dd03cfaa80a903ae80d89f01c6c8eded75a38cb752000901a601e0b8d108b6a59f07000a01a60185a960e1ef2db08b1edb9b13b9970cb08311000801a601a501000801a6018b01001a01a601e801020000000f8d2bdf098606ef87e9fa87038fc9b094c901efdf9cf2df7dcaa1b681398abddeaf229ff1ebe90bb5a5f9a30aefb6a49d0a8bad8bcb03cfe7b6df03aeb9d99901c6e397bb75b2d2c14f000901a301e2d4f708b7b49907000901a3019a99df60e1ef2db68d1edb9b13bbe10cb1d512000701a301e2c302000601a3011f0f8d03001a01a301e5010100000fd502000f9d2bef09860392f0dcaa9901f1dd9de68f7ecfa7fed139c6faf3df22c496c5b90bc1b297930afaf8bead0a9685a2bb03d3d2ea8f03b281e0e901c8b5e4ab76af83914c000901a701f4b7a708c0abe907000a01a701bd8f60e1ef2de69d1edb9b13d0b10cbee511000801a701b301000801a7019d01001a01a701d401000501a7010700810fd302000f9f2bf109860393a5d1ecf301f1fcfdf4c57edff8e7db39cec2c6b522c8db90d30bc2f3daf10afcb0e1cf0a97b0a5a903d490a0c503b2bae1e301c8d08df976bec99b3a9aefe31abae1ad10f6d3cd08c1bae303e3e9ab02a2a5cd019bd1c560e1ef2dec9f1edb9b13d2fb0cc0b706929f02e5b101e4d170a933871ed11e0f9f0a9b09bd0983038101e701a5694d372321150f0b07050301130fd20102000001051003062b0b0d022d06030f0501011000000004011f0c1f1305290b150a01c500090d010fbb02010400330101000100
      (by decide) ⟨930, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,1,true⟩],1709,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block0 (.nil))
      33 2413 0x12a702000dad29ff09861eadfbffe083129bcab386b508a3e7d1b1bb068998e6ace702e1a2c5e5e901d3fb90a3bf6f83c5bda132bbe5b38f1ea3f085890a8bfad78309ce97b6bd47000601b3019a87e7bf01e4abdbef6feaedd73acaa18920cfb1d90ffcfdb119000d01b30188aabf55c1b72894ad188c9b0c000601b30103b8cd03000b01b301ad01001a01b301a601000501b3019102000db92a8b09861ec9a0cc92b712abf9fabea108aba094e28f068ed3a8ea8b02e3e086f68501d5b9d0fa836fe7aab3dd32e993a3931ebf8bc8a50a9583edb709d6e98a8946000601b3019cf8ae8301e5f8f8f370cfafbb3afef4a520ecdab5108babad19000e01b301a58355c1b728b8b918a1ef0b001401b301b901001a01b3019001020000128d02000dbb2a8d09861ecde6d8f09512aed79bdcf308acbef5aa9d068fc7dec9d102e494fcb8df01d5d9b188b96ff7fb9ce732f0daf5e91ec3d093bf0a96c5b19509d8a1adab4c000601b0019db5e4b901f886d5ef09000504950187d7bf20f1cbef108dddd70b000d01b00189b9b955c1b728bebb18a5bd0c001401b001bb01001901b001128c02000512c8010dc52a9709861ee4c598c4eb12bca9c1f68d08b2d8d892e306948deba7af02e69dc886a101d6f891d0c770cb8faa993396c193971edaa78bc10a9e8d83eb09dfbaddd543000602e5019fe8f4c701e7c695f771b3f19f3bb3c7c111000501b50199d9a903000e01b5019fc755c1b728dcc518b7c30b00130eb7010dc502001a01b501fb01000601b501cd2a9f09861ef6ddcbbbe312c79ec6f0d508b7d3dab39b0697dfc2a5c702e7f19e918901d7f7928a9f718dd2cec133b4dfddef1eecb9b8a90aa49392e309e59beadd098b8af98b03a1dece9f0383d8fdd901b383fcfb71f6f2b75a000904a101a3a2d103000d01b0018af19f55c1b728f4cd18c5fb0c001401b301cd01001a01b301ed0100050aa1010dd32aa509861f84aff1d4fd12cfb6aacccb08bbaffc8bc5069abce3c49902e98ffed99701d8d6b2b5c171bfc589df33cbb6d5f11efa8799f70aa8d7ddfd09e9c4d4c343000601b601a396f1c101e9b5cd917cde948b3bf0fdf721ac9da710aab9cf19000e01b601aec160e1ef2986d308001a01b601d301001a01b601e30101000011d902000dd92aab09861f928297ee9712d7ce8ea8c108bf8c9de3ef069d9a84e2eb02eaaedfa1a501d9b5d2e0e371f1b7c4fd33e28dcdf31f87d4fbc50aad9ca99709ededbea906e9938ccd03a4cf94e301ea9c9bd37cde948b3c8ba7c521baf1d510b1d0cd6b000d01bb018bebe360e1ef2998d909001a02f001d901001a01bb01d801000501bb01cf02000ddf2ab109861f9fd4be87b112dfe5f284b708c2e8bfbc99069ff7a681bd02ebcdbfe9b301da94f38c8572a3aa809b33f8e4c5f51f95a2dd930ab1e0f4b109f296a88f09978e92e903a687b8850387da86a301b4f0f3b9738dd58d5e000901b501b8e7cb03000d01b5018ca98560e1ef29aadf09001801b501220ddf03001a01b501ce01000501b501b302000df12ac3098612f8ad9d989908cdfda4c59706a88f89ddb302efa9e1c1dd01dcb2d48deb73b981b1f534bce9adfb1fbe8c81fd0abfaed5ff09ff90e5c109a391acc703aab0a1eb038bdb8eed01b6dde9f774a4b7e358000901b501ceacc503000d01b5018de0eb60e1ef29e0f109001a01b501f101001a01b501b201000501b501a902000df72ac909861380c580f48f08d1d9c69dc106aaecaafc8502f0c8c289eb01dd91f4b98d73eaf3ed9334d3c0a5fd1fcbd9e3cb0ac3f3a1990a83b9cfa709a792b59103abe8c58d038d8691db01b7ace6e174d6d8d558000901b501d5c3c303000e01b5019e8d60e1ef29f2f708001a01b501f701001a01b501a80102000011a302000dfb2acd09861385ffc3b1b308d49787addd06acd596bb9102f1b2ad8f9f01ddd1b4d5f9748c95bfa734e2cfcba91fd4e2f9ff0ac6f6a8d50a86aa95eb09a9e8baed03ace3b1f9038df893cf01b7e1b9fd74f899a15e000901de01daa89703000e01de01c6f960e1ef29fefb08001a01de01fb01001a01de01a2010200001d1b0202350e1d18020a0301030203011000000002032e0713100503141c150201010e28000a08ad010dfd2acf09861388dce4d08508d5b5e7f5eb06adc9cc9ad702f1e7a2d1f901ddf194e4af749ce6a8b134ea979dff1fd9a7c5990ac8b7ecb30a87e2b98d09ab93bddb03ada0e8af038eb194c901b7fbe3cb7588f9c755000901b201dcdac103000d01b2018edbaf60e1ef2a84fd09001901b2010dfd02001a01b2019f01000601b201892adb098613998cac87f108dceeaba6bf06b3848ed7fb02f4a4e3e29501dfafd5baf37580cb9eed3597c58e831ff4c388b50ad1c182e70a90b48cd909b395ceef03b091aef30391879aa501b999dd9f75edbbab3a9aefe358000505c201eb88bd03000d01b2018fd5f360e1ef2aa9891edb9b0c000f01af010805c2018901001901af01118d02000601af01932ae5098613a6ded2a18b08e3888e8f8506b7ca9bb5d902f6adafafd701e0ceb6838175d3dfac9f35bdababb1208b9a80b70ad988d5bd0a97cdbd8309b9ecdd9503b2c4bf810393a49f8701ba9dada56dfe9fdf54001901af0190bc8155c1b72ac79309001701af019301001a01af01ff0100050493010e9f2af1098613b78e99d8f708eac0d1bfd906bd84ddf2fd02f8eaf0bff301e28cf6d9c576b7c4a2db35ead99bb520a6b5c3d30ae291ebf10aa09f90cf09c1eeeea903b5b585c50395faa4e301bbbba6f96edbc49b3a9aefe359000501b201f0879b03000d01b20191b6c555c1b72aeb9f12b6dd0c000501b2019f01000501b201b701000801b2019f01001a01b201ed0101000010e302000ea72af9098613c2839ed3bf08efbbd3e09106c0d6b4f19502fabec6cadb01e38bf7939d76fa87c7833688f7e68d20b8c7f0bb0ae897fae90aa6809dd709c79af9e103b7aadf9d0397dea8cb01bca4cdb16f99dcc33a9fe19d1abae1ad0ff1b1e56a000d01af0192889d55c1b72b83a712b8a30c9bd10692e102e5b101d6c918000601b201200ea703001a01b201e201020000000eb72b89098613d7eda8c8cf08f9b1d8a18106c7f9e2edc502fde5f2e0ab01e589f886cd77ff8e8fd336c5b4fbbd20dcecca8b0af4a498d90ab1c2b7e709d1f390d103bb9692cd039ba6b09b01bdf79aa170968d933ae0f4cd1abae1ad1083949508a8b4c503e3e9ab02a2a5cd0193abcd60e1ef2bb3b71edb9b12ccf30c9bd10699d102e5b101d8b970a933871ed1210eb70a9b09bd0983038101e701a5694d372321150f0b070503011310cd010101b500410101000100
      (by decide) ⟨854, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block1 (.nil))
      26 2203 0xcc7299909861cc684f6b3c91190b693ebdf07e4c794d3f105dae7b1a3f502cc97dc9bfb01c7a7eac3fd68b3abcea32fba9fbaed1cbcc689db09beecd8c90984e1aff708b1c8b9c10381cb8ffd02e5edbdeb01d6dba58d6994bec55c000501b801c491a103001201b80198fd55c1b725e1c716d4910b000801b801b501000501b8013ee31ed1210cc707001a01b8018501010000148102000cc9299b09861ccacb8391a7119393b58ab107e5e5f59bff05dbdbe783bb02ccccd1ded501c7c7cad2b368c3fcb7ad2fc1e78dc31cc18ad4f509c0ae9ca7098699d39908b2f3bcaf038288c6b302e6a6bee501d6fdbfa369a59eeb6400050f9801c9a8cf03001201ce01adb355c1b725e7c916d7df0b000701ce01b7fb02000b01ce01c901001901ce01148001020000030a0d011818541a082c080a04090e150008038101f702000ccd299f09861cd3d79ccce31198cdf7c7d507e8a3b6ac9b05ddc4d2c2c702cdb6bce48901c8878aef9f68e59e89c12fd0f6b2ef1cca93eba909c3b1a3e309898a99dd08b5c9c28b038383b39f02e798c0d901d7c1f3cf69c6dfb75e000501b501e4ebf903001101b50180d69f55c1b725f3cd16defb0c000701b5019fed02000b01b501cd01001a01b501060c95010cd329a509861ce1a9c2e5fd11a0e5dba3cb07ebffd884c505e0a1f3e19902ced59dac9701c8e6ab9ac1699790c4df2fe7cdaaf11cd7e1ccf709c7f5eefd098db383c308b9cacad50384bbd6c102e8c3c3c701d8a8c29169f980a95b000501cc01f3c0a703001201cc0193c155c1b72685d316e9e50b000801cc01b301000b01cc01d301001a01cc01e701000507da01062c22083402020a0a01020c0c000704d60113e302000cd529a709861ce5efcfc3db11a3c2fcc29d07ed9eb8ccd305e196a9c0df02cf8a92eef101c9868ba8f769a7e1ade92fef94fdc71cdca6989109c9b7b2db098eeba6e508baf5cdc30384f98cf702e8fcc4c101d8cadca76a89e0cf3a9aefe31ef8b1e167001201b801a7f755c1b7268bd516edb30b000701b801a1f502000b01b801d501001a01b801e201000501b801d502000cdb29ad09861cf3c1f5dcf511abdae09e9307f0fadaa4fd05e3f3cadfb102d0a8f3b6ff01c9e5abd49969d9d3e9873085ebf5c91ce9f3f9df09cdfbfdf509939490cb08bef6d68d0386b1b09902eaa7c7af01d9b1aae96abc81c15e000501b80187868f03001101b80181e59955c1b7269ddb16f89d0c000701b801a3bb02000b01b801db01001a01b801d40102000013bd02000ce529b709861d8aa0b5b1cb11b9ad86b7ad07f794bd8dc305e8b9d7bd8f02d2b1bf84c101cb848c9ca76aace7f6b930abd292f71d80caf1e109d5c3d0cb099aadc0f508c5cde4b30388e4c0a702ecc4cc9101dadcadd76b8fe2ff64000501e5019fbdb103001101e50182cba755c1b726bbe5178aa30c000701e501a68502000b01e501e501001a01e501bc01020000100e0214033001181d08040601010e000000050518061203210a01012b0505010c0301010101142c000a0a9a010cf929cb09861db7ddb4daf711d4d1d2e9e10883c882decf05f1c5f0f8cb02d6c2d69fc501cdc1cdacc36bd390919d30f79ecdd31dadf8e1e509e4d2f5f709a8e0a1c908d2fc80ff038dcae0c302f0fed5d501ddb2b3b36cb7a5fb5b000501b901d0abf503001201b90197c355c1b726f7f917aeaf0b000701b901ab9902000b01b901f901001a01b9018f0101000001070081000cff29d109861dc5afdaf49111dce9b6c5d70887a4a4b6f905f4a392979d02d7e1b6e7d301cea0edd7e56c8582ccbb318df5c5d51dbbc6c3b309e997c19109ad898baf08d6fd89c9038f8383e502f2a9d8c301de9981f56ce9c6ed65000501b801df80a303001201b801d4e555c1b72789ff17b9990b000701b801acdf02000a01b8010cff02001901b80113830101000012fb02000d8329d509861dcebbf4afcd11e2a3f982fb0889e1e5c79505f68bfdd6a902d8cba1ed8701cee0adf4d16ca6a49ecf319d84eb811dc4cfd9e709ec9ac8cd09aff9d1f308d9d38fa5038ffdf0d102f39bdab701deddb6a16d8b87b965000501ce01e8e39703001101ce0184fdd155c1b727968317c0b50c000701ce01ade302000b01ce018301001a01ce01fa0102000007131705130104290216031817020e14000705dc0112f702000d8529d709861dd382818dab11e5819aa1cd088b80c68fa305f780b3b5ef02d98097afe101cf808e83876cb6f587d931a4ccbdd71dc994a58109eddc8cab09b1b1f59508dafe92930390bba78702f3d4dbb101deffd0b76d9be7df3a9aefe31fedd4d167001101b50185928755c1b7279c8517c4830c000701b501aea502000b01b5018501001a01b501f601020000000d9d29ef09861e89cb99f2931285e0a991a50899f1ccf0cb0681f5b8b0b702ddfb99d09901d1fd8fb08f6dfebef4d131ffa89ddf1dffcbabb909ffeeb99309c2d59cad08eb82b4bb03969cb48f02f980e6e901e29a8abf6ee4eba761000501b501a8a68903001201b501878f55c1b727e49d17efab0b000701b501b4bd02000b01b5019d01001a01b501c501000601b501a129f309861e92d7b3adcf128b9aebcec9089caf8e80e70683dea3efc302dee584d5cd01d2bccfccfb6e9fe0c6e5328eb7c38b1e88d4c1ed0a82f1c0cf09c5c5e2f108edd8ba97039797a0fb02f9f2e8dd01e2debeeb6f86abf33a9aefe320b288fd0ff0879b66000e01b501affb55c1b727f0a117f6c70b000701b501b5c102000b01b501a101001a01b501bd01000501b5010da329f509861e979dc08bad128df88ced9b089dcdeec8f50684d2d9cf8902df99fa98a701d2dcafdbb16eb0b1afef3295ff95e11e8d998d870a84b384ad09c6fe869308ef83bd850397d4d7b102faabe9d701e380d9816f978c993a9eb18720b6fab70ff181df08a8b4c503e3e9ab02a2a5cd0187c4b155c1b727f6a317fa950c9bd106929f03b68301d6b770a933871ed1210da30a9b09bd0983038101e701a5694d372321150f0b070503011312b9010101b200330101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block2 (.nil))
      24 2006 0x504e701e302000bfb28cd09861b999d92c9d510a8dea4dfb30bd3fa9a9fc907b5b6bf9fdd05b89fb6f59102bcbceab59f01bdf1a69ff963bbacb5a72d9afcf5a91b9097dfff0985b2cad508ce86f3eb4c000601d101efacfbf904000601d101928ec1eb49bc98e521b2d18b1484e3ed0abfbab314000501d101d485ed7a90f971accf23fcfb1edb9b15cafd12000701d101a2d102000501d1013be71ed1220bfb07001a01d101e2010200001506011f24071602040e0618160313000c088d018728d909861bb4c1defc8910b98dec979f0bdfd38490cd07bcef82d0b105bdd9f9b2b502befaabc5bb01bfafe6f6bd649f91abe32dc8aae5ad1babb3a39b098ebbe18908d6d8c7b748000601d601f29dc2bd04000601d60193a18db74a85f3d921d491d71498f1810ac9fe9f14000501d601d6db817b8bbd6ce39524a1871edb9b15e0d112000701d601a5f502000601d601a31ed1220c8706001a01d601bb010100001107020e21120711070e0420161200050396010601c201000015a902000c8d28df09861bc2948595a310c1a5cff3950be5bfb9898f07c0cba4a8db05c0b79ad18702c0998c8dc901c08f87a1df64d183e7812ddf81ddaf1bb98184e9099380aca308db81b19d4f000601c001f3d5e5df04000701c001a4e2bb03000901c001a2f7cb0acfa09507000601c00185cb7bc8df6d99a724b38d1edb9b15ebbb11000701c001a7c702000601c001c11ed1220c8d06001a01c001a8010008039201159d02000c9128e309861bcba09ed0df10c6e092b0b90be9b2b1d9bb07c388e5b8f705c2a086909302c182f792fd01c0cec7becb64f2a5b9952dee9182db1bc28a9b9d099683b3df08ddf1f7e14d000601d201f4d0d2cb04000601d2019fd9b5d704000901d201a9d1a70ad2e1b907000501d201d8f7a77bf1cb6dbdb324bf911edb9b15f2d712000701d201a8d302000601d201d51ed1220c9106001a01d2019c0102000016181a1d100801270b0c02050312000903a601158b02000c9728e909861bd8f2c4e9f910cef7f68caf0bef9ee6d1fd07c6e58791a105c4fda7aee502c2a1d7db8b01c1ade7e9ed65a497f4b32e84e7fadd1bcfd7fceb099ac7fef908e29ae1c74d000601c001f688f5ed04000601c001a0a8b2c104000901c001b3d7f10ad883af07000501c001daa1f17caeed6df3c524d1971edb9b15fdc112000701c001aaa502000501c0013cf31ed1220c9707001901c001158a010200000107008114f302000c9f28f109861beb8af7e0f110d9ecfb86f70bf784d7f2d507cbe089b1d905c8cefeacfd02c3f5ade5f301c2ace8a3c565e6db98db2ea386c5b51be1eaa9d309a0ce8df108e7fbeecf57000601e501f7fecfc504000601e501a191d8f904000904da01c18ba90adf85f707000601e50185a97d80c56ebbdd24e99f1edb9b168bf911000701e501acbd02000601e5019b1ed1220c9f06001a01e501f2010200003c16020a0e04110201052e010e05010110000000210b0418031518100206141c18010e28000b04ee01a328f509861bf497919cad10dfa7bdc49b0bfaf7d0c38107ce9dcac1f505cab7e9ec8902c4df98eba701c2eca8c0b16687fceaef2eb295eae11beaf3c08709a3d195ad08eaecb59348000601bc01f8f9bcb104000601bc0195f793934bb1f2bd22a2a8b314c7e58509ffb4bd14000501bc01dcf7857da9b16edfe924f5a31edb9b16939512000701bc01adc902000601bc01af1ed1220ca306001a01bc01e70101000014d102000cab28fd09861c86afc493a510ea9cc2bee30c82ddc1e3d907d398cce2ad05ce89c0eaa102c6b2eef68f01c3eba8fa8966cac08f972ed0b4b5b91bfd85ecef09a9d7a4a508f0cdc29b52000601b901faef968904000601b90196d8f09b4be384b522b8d3bb14d598bd0a85f6b514000501b901dedabd7dfb896fa881258dab1edb9b16a1cd12000701b901afe102000601b901d71ed1220cab06001a01b901d001020000000caf298109861c8fbbddcee110efd784fc870c86d0bab48507d5d68df2c905cff2aca9ad02c79cd9fbc301c4aae996f566ebe1e1ab2edfc3dae51c868f83a309acdaabe108f3be88df4f000601f901fbea82f504000601f9019789dedf04000901f901dbf2990a8997b107000501f901dfcc997ea3f56fcc8d2599af1edb9b16a8e912000701f901b0ed02000501f9013deb1ed1220caf07001a01f901c5010100000c1c1b0512064807050507010c0000000401190217191007011815030f0a0e2400071801020f01021404180b070a1301181714061011000a02f3010cbd298f09861cafa6b6def31182e3edd2c50c94a2e0cd9f07deadb1ebab05d6a1a4c69702ca8f90ceb901c68989fbef67e097c0f12f94b99dbf1ca5ef91d909b7a585f308fdc7ffcd49000501b30102ff97ffef05000701b301b4e1cd03000901b301f3ac9b0a94cae307000501b301e2da9b7fb2ef70cab725c3bd1edb9b16c28b12000701b301b4d702000601b301b11ed1220cbd06001a01b3019f01000501b3010cc1299309861cb8b2d09aaf11889eb08fe907e0eaf2fbc705d88a9085a302caf8fbd3ed01c6c8ca98db6881b993852fa3c8c2eb1caef8a88d09baa88daf0980b8c69106e9938ccd038092ecdb02a386aeef0198e5d0914fb0a48729ca86d914fa85f70a97ebdf05a5ad8902e3cbf77fdbdb70eec325cfc11edb9b16c9a70c9bd106929f03b5e301d6b770a93ec51ed1210cc10a9b09bd0983038101e701a5694d372321150f0b07050301131495010101b0002b0101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,1,true⟩],1459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block3 (.nil))
      20 2249 0x80314180a11620b3506020d0b0d00050cca010f21160212140a16020315190c0d000a03ca0106028f0119f5c1c89b9d0fc6c0f890ab0b8de59ef9b10788e3aafbe50597c0a885b903d9f78aa8bb24000601eb01029cadeccbbd06000601e5010181a0bcffb306000501df013ca8e0ddcb05001901da010506eb010a01d5010512dc010501d00101c2f894b101aed0cfa90196849285018b9efca37cde948b5fbce8c958cdf1ff4fb0a4874681f7ad40fdb1bb3a9aefe33281b0d734003501a401330bb303001a039401f5010bfb024de0c4d8d1d70bb32885098602adcbe3d3f701b4faa298e15ee4ceeebf2b8ae9d59119ecf2ccd708cefbc49d089a9cfea307ced8e5f502de89d4e102c4f2f7a701d285e6877cde948b40fdb1bb1fe9cdc311dcb0b309a499ad04c5f8e502c486f574b1e16c82a722a4b31edb9b14c98575000701f0018ef902000501f00138ff1ed11e0bb307001a038e01fa010300001a060413170204181503180e0a020e0602011218000a08f0010601d9011a90e694cdd10fd6f0bfc8970b99be88eab507909beeacb9059cfaeac2dd03ddea82f8e702b089a4e493029ed99baef130000601a9010182a8c6cfbf06000501a3013ce8a0fab7050065019e01270bbf03001a03a601c1010be7024eb2b2bde8f30bbf2891098601b6b8e2efa55fc8b3e4fb2bb897c5951a888e8ff308d884dad108a2eed1ef07d6daf78902e0fa9ba502c7c8fd8301d3e2f6e3440005028801c1e5e7208b8e8f11ef84bf09adfca104caddb902c6dc8975aca56cf48322c8bf1edb9b14ded9260007028801929d020006028801bb1ed11d0bbf0600190288010be0010300001402021d0d3302131b03030b05010415000702a301132f190a1c2206020e0101010c0d000a0291019902000bc9289b09861aa7c4d4a2a70fe4c2e5e1b10ba39db6b3a30796b5d194ff05a1c0f7a0bb03e189e7bbe102b291f0b1d502a0d2d7d78701b7d7c3b7b3018399f9a7c9609bc7f2ad3d9d96bd912bddfde2c31a9ee587f508dfccada708aa88829907ddb285af6800060bf601e3adabb302c9e681e501d59b9a857cde948b41fae6e120a783f911fecac909b68ed704cedbff02c8f8af7692b36dd2e522e6c91edb9b14f0df390007028c0194fb020006028c01ed1ed1280bc906001a028c0198010bcf02050404180b1005040402010f010d02010302030102061605040000061a020e09161601041826020205010130000a08bf01179102000bcb289d09861aac8ae180850fe7a08780830ba596f2dbb90797d4b1dd8d05a2b5ad808103e1dcfbc99302b2c6e5f4af02a184ca92a501b7f7a3c5e90183b0d09fcb60ac98dbb73da7e197a32be5c5b5991aa3a9d38f08e18df18508abc0a5bb07dedd889d02e3eae1e902ca9f82df01d5c087bf78000501d201869a9320accedb1281d8cb09b7df9504cfc28d02c9b19d76a6e96de5df22eccb1edb9b14f4ad26000701d20195c102000501d20139f71ed1270bcb07001a01d2019001020000178102000bcf28a109861ab596fabbc10fecdac9bda70ba989ebabe5079a91f2eda905a49e98bf8d03e383a3e3f702b3b0d0f9e302a1e8af88e101b8b6e3e2d50183ddfe8fcf60cdbaadcb2bf4d4dac51aacb2e9c308e490f8c108aeb0ebff07e1b38df902e4e5ced502cb9184d301d689e2b378000501e7019d80f720b7e49f1287f4cf09bb809104d18ea902caa2f976cfd56e8bd322f8cf1edb9b14fbc926000701e70196cd02000601e7018b1ed1260bcf06001901e7011780010200000e0302042a1802601107281e02010e15000b04fe01d128a309861ab9dd87999f0fefb7eadbf90bab83a7d3fb079bb0d3b5b705a592ce9ed303e3d6b7f1a902b3e5c6bcbd02a29aa1c3ff01b8d6c3f18b0183f4d587d160de8b96d52bfc9cad9b1ab0f7b4dd08e5d2bc9f08afe98fa107e2de90e702e5a3858b02cbca85cd01d6aecfed6e000501c901a8b4a920bdaf81128b82d109bcd0cf04d1f4b702cadbe776e48b6e9ecd22fed11edb9b14ff9726000701c901979302000601c901951ed1260bd106001a01c901f901000604ee01d528a709861ac2e9a0d4db0ff4f2ad999d0baef6a0a4a7079dee94c5d305a6fbb9dddf03e4fce08c8d02b4cfb1c1f102a2fe86babb01b996848df760fface8e92c8babd2c71aba80cb9108e8d5c3db08b2d9d5e507e5b496c302e69df1f702ccbc87c101d6f8aae168000501cc01bf9b8d20c8c4c512919ed509bff1cb04d3c0d302cbcdc3778cf76ec4c1238ad51edb9b1586b326000701cc01989f02000601cc01a91ed1250bd506001a01cc01e90101000016d302000bdb28ad09861ad0bbc6edf50ffd8a90f5930bb4e2d59ce907a1cab69dfd05a9d8dafcb103e6f69cb4a302b5ee9289ff02a493ddec9501b9f5a4b99961b19fa4872ca282cac91ac7ceacdf08ed9a8ef508b782bfcb07e9b59f8d02e7d6959902cde78aaf01d7e6f38f7cde948b42e1b5a320d9a4eb129ac8db09c4e38504d5f2fd02ccf88d77ca996efdaf239cdb1edb9b15919d019d000701d90199f102000501d9013ac71ed1250bdb07001a01d901d20102000009271812060a0c021813050a040502041016000a0385010be728b909861aebe093a0a9108db9d8acff0bc0bbbf8ded07a982f9ced105af939db9d503eae99584cf02b8abd39a9b01bbb3e58fdd6295849ac32ccfb0bacd1ae2e9effb08f6a3a5a908bfd4939702eac6dbdd02d0bd908b01d9c483eb01909a999748c1abf920fae5b713e3a3a10aadf3ff73000501bf01cfcda178c4dd6fef8b23c0e71edb9b15a6f112000701bf019d9502000601bf01831ed1230be706001901bf0116a702000501bf010bf328c509861b8784dfd2dd109de99fe4eb0bcc94a8fef107b0bbbcffa505b4cddff6f903eedc8dd4fb02bae994aab701bcf2a5e6a162f8e990ff2cfcdeaad11afe85b39708ffacbbdd08c8a5e6e306e9938ccd02edb7a2a102a386aeef0191ace4e3498b86ed219ca68313f7b0b50ab8b7eb05a5ad8902d2a2b579bfa170e0e723e4f31edb9b15bcc50c9bd106929f03a0b901d6b770a93bbf1ed1230bf30a9b09bd0983038101e701a5694d372321150f0b070503011315fd010101bc00250101000100
      (by decide) ⟨729, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block4 (.nil))
      27 3592 0x1a0404170323200401040e05011a160110110005100131182b0302090917110f0a0b000c27d1010601d30118b1fba4dcd30ed196e2eae50ab9fdfdb9ff12000c01c10103bdffa9e8d506000601bb01028bccb2d8b306000601b50179d1a2d6dd05006a01b001260add03001a038601c3010df1024995f1ee95f90add27af098606d3b8f2df8b04f0b2a0f8f7029be8a69fd901aaa4fdaccf5999bbc89128c5e0f29f18a9edaaf9088df9e3d307dca991ed07959eeafb02c9b8b0cf02b1dfcea901c5d583c956000501d601938fd51df9becd10d6d5dd08de94c304a3d28b02b0f9fb6dc3cf65d3a920a1dd1edb9b13adeb26000701d601f7b702000601d601d11cb7200add06001a038601e1010300001b91020009000601d80118c493d7d3cb0edc8be7e5ad0ac1e3eedad712000c01c60103c0cbfa9e9d06000601c001028d93fcc5ab06000601ba017aabfeb6e505000501b501398bffa28d05006501b0012701001b01b0011b90010dcd0249ccbb86fae10ae527b7098606d8b3f4ffc304f483f7f78f029dbbfcaac101aba3fde6a759dbfeecb928e3ffbcf718bbffd7e10893fff2cb07e28a9ef5079acaf6b302cbae8aa702b3c3d29101c6e8b9b17cde948b3dc0dd9d1e8fe9d510e38de508e4d6bb04a6eac302b2ddb36e95a7669f9120b9e51edb9b13bca30182000701d301f9cf02000501d30135f91cb7200ae507001a038301c8010400000006000601d80118ed8aca9f990ef4d392f98f0ad3a98dc49d12000c01c60103c6b8af96df06000601c0010290d582dab906000601ba017bf88ceef705000501b50139eb9fcdaf05006501b0012701001b01b0011aa3010d9d024ac79fdeddcb0af727c9098606e3c8da88c104fc9bdbd38502a1989e82eb01adc1dee88d5af1d69e9329a884a4fd18e4e8fccb08a1cdd49907ef84dca707a6ce909102cfd6f48d02b7c4dadb01c9b492bb57000501fe01a7abdf1ec28ac710ff8bf708f3aae904ae81c102b6dd916fcd8d67c9db20eff71edb9b13dce126000601fe0102fec503000501fe0136d31cb7200af707001901fe010d91010300000c030a1816231d040222070c0c0000000d1d281b03110418090b04010c23000a09cf010601dd011983e989f3ef0f82a5b992a90add88bb8d8b12000c01cb0103c9d893d9d906000601c5010292cebf82cf06000601bf017ce9bfc78105000501ba013aa095908905001901b50105038b014c01b001280b8103001a038b01eb010cf9024b8bbb9ddbcd0b8127d3098606e9e2bcf1870580e1e8b0e302a3a0e9d0ad01aee0bfb09b5bc4eaabc529cdeac2ab18fbbff4cd08a995a6ef07f69e8cd107ada59eb702d28a849b02b9e1dfbd01caecb5dd7cde948b3ee0acd91ede80b1118ed28108fbbd9f04b2808702b8f9b770b39b68a8bd218e811edb9b13eee70181000701db0181a302000601db01851cb7200b8106001a038501f50103000019a1020009000601dd0119a3d3e384810f95b2a1e8e70aeadae1a6a506f2b9e0e9e918000601c50103ce9ea0b7b706000601bf010295abe0a1a106000601b9017e88a08f8f05000501b4013aeaa0878705001901af01050389014c01aa01280b8f03001a03a601a0010cd3024beafba98c830b8f27e10986058790e0cdcd02a693a0a3a301b0bee095955cb9a08b8b2a82e08585199ba0838308b3e081810880a883bf07b6d2b2b902d5b8819502bcf0e69301cceeb3f350000503a601b094b71f858bdf11a4b48f0986f0d104b7cae902bc87b971c29569ad9321b88f1edb9b14888926000701fc01858d02000601fc01cb1ed11f0b8f06001a03a601d00100080dce01198d020004000601fa0119acdffcbfbd0f9aece4a68b0aeecdd9f6d106f4f7a1fa8518000601e20103cfc4c8d29b06000601dc0102968fc597dd06000601d6017eb5cdff9305000501d1013affb5bbab05001901cc010503bb010a01c7010503bb010501c20101bed4f1d105000703bb01def8a5018898888308000503bb01b0e3e903003901aa012e0b9303001a049f018c010cc7024c869ff5beb70b9327e509860588f9cc8cd902a6fd8ba8d701b0fea0b2815cdac1dd9f2a91efaab119a4a999b708b6e388bd088398ca8307b9a8b89502d6b2ee8102bde2e88701cdb88ee7500005049f01c6fb9b1f90a1a311aad093098a91cd04b9978502bcf99571eb8169d38721c4931edb9b148fa526000802f5019901000602f501df1ed11f0b9306001a049f01c601000510e701050102020b042112061503042b031204011212000a10e3010602de0119b1a6899d9b0f9dca85c4dd0af0c7969ee706f69682c29318000602c60103d097dcdfcd06000602c0010296c1b7d2fb06000602ba017ecca4f79505000502b5013b8a8095bd05001902b00105078a010a02ab01050a91010502a60101bef78be70500060da60192f9a1f30188b0bfa57cde948b5dc1c48f56e4d6e94fb0a48744c9d41c00050282013a9aefe330fde0d12dbaeab70c000510e40195ec851db1ed971cf6f2a31ba3a6a10f000810e40112d9f48311adde9508000510e401adf7b90cb2fa8f0babbc8109e5f9dd098be28b08a8b4c5069dfc8105e4ca8705a5ad8904b9fd930490fe8503e3e9ab02d5fea533002501aa014701001b01aa011981010cc1024c93f29bd7d10b9527e709860589ee81ec9f02a7b280ebb101b19e80c0b75ceb92c6a92a99b6fd8719a8ede4d108b8a4cc9b0884d0eda507bad3bb8302d6f0a4b702be9be98101cddcfca151000501da01d2aecd1f95ec8511adde95098be28b04b9fd9302bdb28371ffb769e68121ca951edb9b1492f326000701da0186df02000601da01e91ed11f0b9506001a038401c0010303000606890118ef020004000601d80119bab2a2d8d70fa384c882810af4ba8eef9306f8d3c3d2af18000601c00103d1be84fab106000601ba010297a59cc9b706000601b4017ef9d2e79905000501af013b9f95c9e105006501aa01270b9903001a038501ee010cbd024caf96e88a850b9927eb0986058bd6edabab02a89bebf0e501b1ddc0dda35d8cb498bd2aa8c6a2b319b1f6fb8508bba7d3d70887c1b3e907bda9c0df02d7eb91a302bf8deaf501cea6d7957cde948b3fe995b11fa181c911b3fa99098f838704bbc9af02bea3df72a8a36a8bf521d6991edb9b149a8f7b000701db0187eb02000501db0137fd1ed11f0b9907001a038501b70104000018d1020009000601dd0119c884c8f1f10fab9cabddf70afaa6c3e7d506fcafe5aad918000601c50103d3b7c1a2c706000601bf010298baf3fb9106000601b9017fbdd7cf9f05000501b4013bbef5d89705001901af01050387014c01aa01280b9f03001a039601d0010cab024cd88ddad5d30b9f27f10986058eb48ec9fd02a9baccb8f301b2bce188c55dbea6d3db2abf9d9ab519bfc4dcd308bfec9ef1088bea9dcf07c1aac9a902d9a3b4c502c0b8ede301cf959fc350000501ec018bafc71fb1e1ef11bda49f0993f4c104bdfbd902bfcea972e5c56ac4e321e89f1edb9b14a4f926000701ec0189bd02000601ec019b1ed11f0b9f06001a039601a80104000001070081000a000601ed0119da9cfbe8e90fb691b0d8bf0b828cb588ad0781aae7cb9118000601d50103d68491d88f06000601cf01029a82bde88906000601c901018098b3afa706000501c3013be9a0c0df05001901be01050395010a01b901050395010501b40101c1aaf7ad0500050395013d01aa012b0ba703001a03af01ab010c97024d8ed6f3babb0ba727f90986059285e5c89502ab8ea2c3db01b3bbe1c29d5e80e9f8832addbbe58d19d1d789bb08c5f2ade90891cbaad707c6d6d4e102db998e9d02c29cf1cb01d0a8d5ab50000503a901b8fd8f1fc88cf711c9dca7099ab6b904c1949102c1b1e173b79d6b90cb2280a71edb9b14b3b12600070285018bd5020006028501c31ed11f0ba706001a03a90195010300001899020009000602870119e3a995a4a50fbbcbf395e30b85ffadd8d90783e8a8dbad0593eed187a103d7aab9f2f324000601e301029ae6a2dec506000601dd010180c5e19fab06000501d7013bfeb5f58305001901d2010503be010a01cd010503be010501c80101c1efabd905000703be019aebcd018abd9f9b7cde948b5ef9e7b1588fd9d714000503be01d0e5b503003901a401310bab03001a03ee0198010c8d024da9fbbfecef0bab27fd098602abf88dc98f01b3fba1df895ea28bca972aeccb8ab919dae09fef08c8f5b5a50894bbf19b07c9acdabd02dc93fb8902c38ef3bf01d0f2b09f4a0005048101cfe3f31fd3a2bb11cff8ab099dd7b504c2e0ad02c2a3bd73e0896bb6bf228cab1edb9b14bacd26000702ca018ce102000602ca01d71ed11e0bab06001a0481018c0104000010092f010e041406010330020f080e14000a03f0010602ca0119e7efa282830fbea994b4b50b87f8ea80ef07858789a3bb0594e386e6e703d7fdce80a524000602a601029b989599e306000602a0010180dcb897ad060005029a013c8980cf9505001902950106e9938ccd05000a02900102a386aeef050005028b0101c291c5ef01aed0cfa90195b5959b018ad5d6bd7cde948b5f8ac7d7589f9fe14fb0a48745dd89f340db97a53a9aefe331e787892e9cc7bf29ca86d91fd8ed9d1df1849f1db58acb1bddf7d91abae1ad18f99dcf13828eab11d386ad0ff0879b0dcad3b164002d01b7013d01001b01b701188f01070404030f21050405010103140204030807010114054db7cde686890bad27ff098602acad838be901b49b81edbf5eb2dcb3a12af492dd8f19dfa4eb8908cab6f9830895f494bd07cad7ddab02dcd1b1bf02c3c7f4b901d1979dd97cde948b40db97a51fd8ed9d11d386ad099fa7f304c3c6bb02c2dcab73f4bf6bc9b92292ad1edb9b14be9b0c9bd106929f038da701d6b770a938e11ed11e0bad0a9b09bd0983038101e701a5694d372321150f0b07050301130c87010301bb002f0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,2,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 190 0x11810200050601f10100050601e50100050601cf0100050601bd0100051e01b70271021d100701110715031701180d0a02100502000010b11900050601af0100051f01a902191602120718170d0c110c0211010e0510a70203000010a71a000506019b01000506018d0201000010850700050601ff0100050601eb0100050601e90100050601d7020100000fd5021c110318160333030e0304010c050fd3020300000fbf020c071d100814041503151e0a0b010e05023000430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block6 (.nil))
      35 189 0x13870209180b0d2d010241030201020c0513851300051d01fd0100051d01f90213140d1106310309050501020c0512f70203000012c91800050601c10100050601bd0100050601a90100050601930201000012910700050601ff0100051d01f1021a070d262e321104010101010c0511ef0203000011e71800050601db0100050601d10100050601b50100050601ab0100050601a50201000011a30208040312021c781105021804210902011005020000119102012100450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_11Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block7 (.nil))
      36 351 0x15c10211020401144c12060711021501010e0515bd1500054301ad020b01021804271e300312030101020e0515ab02061c090a35181408090704010c0515a90205000015a10213031c18120615030f051c1404010e05159f02030000158f0214061813052905131d020506060403011005158b5900051d01f7021d05021813030218090c02010e150d170101120514f50203000014eb021504010218220e151b090e010d0702010101120502000014d53800050601c90100053301a3021a050134081011030404141503020a0d100514a10208010111071602020c04700e36060607100504000014992e00050601890201000014850700052101fb022231010b1e0402011712070d01030602100513f71600052101eb0100052101e7020f0802181e16060209033d0502020102100513e30203000013d91c00050601c10201000013930204040104080c180216482a04023013061005021b00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block8 (.nil))
      36 372 0x19a7020100001993021302041d29020116021814050c05191800057001198702211f1217030301062a0c010902010e0519831500051701f5021a0215031410061b1b11150b0c0518f31200052101d70100052101b10225120a2d01021813050e030201020201100518af02030000189f0201000018950203062b0120091e190509060101030e0518913500053101fb020605020c02210f1b0601122b05040201100502000017c70204030e0c01180c603308190305110e0517c32c000545019d02020a1809271832040605040201010e05179b020e04061206141c060b063e01080101011005179902050000179502170314072b230117100b10070c0517930203000017854600052301ff020314040501260a1502191802110102010101120516fb1800052701ef0100050601d70201000016ab020d0322090e191107171b0c0303030101100516a90203000016810201000015e702150403161a18090c0201260517030202100515e502033f00450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1307,1,true⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block5 (.nil))
      12 1578 0x11b090b02010118750f2002041101051011000903da011ee1020004000601d80117b796ccf9e906000601d2010a85aea0fdad06000c01cc0103acba8aff8f06000601c601028189a0998906000601c00174ecf7aea705000501bb0136c3f3b7df05006501b601270aa703001a03d901e001000503d901a5c3e6edbb0aa726f909860e87c0e1afbf06b1fac3c49104d7eaf5e5950290d3c196db01a3cbdaa79d55d8b5b38326f9d2ba8d17afb1bcbb07e590bee907b5b9d9d706f1959de102bcbdf39d02a5dcb4cb01bdf1f8ab56a893e53adfa48f1ce2dbf71082dba708b297b9048e8d9102a4fae1699c9d61d3cb1effa71edb9b12ccb108b9ff05d9d902e8d5018a000602a301c31cb7210aa706001a03d901b0010400001a04041a1404210c020f060418020b0106030101140000002c040f08011008181402010130031101032e000907a2011a050315050a3b01010113031a020c0501051213000c0dc3010601d80117bbdcd9d7c706000601d2010a87a7dda5c306000c01cc0103ad8d9f8cc106000601c6010281bb92d4a706000601c0017583cea6a905000501bb0136cebe91f105006501b601270aa903001a03d201cf010fb50246b3968d86d50aa926fb09860e8a9e82ce9106b399a48c9f04d8dfabc4db029188b6d9b501a3ebbab5d355e9869c8d27819a8ce317b3f687d507e6d282c707b6f1fcf906f2c0a0cf02bcfba9d302a695b5c501be96e5e556b8f48b3aead7c11ce8a6d91085e9a908b3e7f7048ef39f02a5b3cf69b0d361e6c51f85a91edb9b12cfff08bbd105d9d902e99b01c781689f33cd1cb7210aa9019c001a03e101a70100050786010602b00117c9aefff0e106000602aa010a8d94929e8506000c02a40103af86dbb4d7060006029e010282d0ea868106000602980175c7d38eaf05000502930136ee9ea0a7050019028e01050786010a028901050786010502840101b1a6d58505000607860188bad7e97ed2bcdf7cde948b56eb94fd50cbe0eb4fb0a4873fd78fb13b8cf1d73a9aefe32dbe9da32a9bbef529ca86d91cf986ff1ba5ab951aeecaf91abae1ad40003101c5013801001b01c5011e9b0106070501010707210a06110306150201100546dc8cffd2a30aaf278109860e92b5e6aa8706b6f5c5e4c904dbbccce3ad0292a797a1c301a4cadae0f5569af8d7ab2797f184e517c1c3e9a307eb96cde107bb9ae6df06f6c1a99902beb3ccf502a7c0b8b301bf85ae9356eb94fd3b8cf1d71cf986ff108f93af08b8d9b10491a5c902a6de9969edf5629fb31f97af1edb9b12dae90197000701ef01eaed02000501ef0133eb1cb7210aaf07001901ef010f8d01030000440420102d0201150101011b0f02010102011219000a06bb010601d8011896d6d8aa9f06000601d2010aaea593c8fb06000c01cc0103ba8cb198a906000601c6010289a183f4ff06000601c00178c99986d105000501bb0138a2949cd905006501b6012701001b01b6011c95010e930248c48488fedd0ad127a309860ec0e79bb2f906cc80afaeb704eaf7debbd30299aae58fbd01a8e6bcd68b58b5d6d1d52898b3829b188ed1e7dd0884f0cd9f07d3d7bea1078d9cd9e702c6c7ea8b02af89c8cd01c3f7f2ed5987fa833ccedba91dd7fe8110c481d108d4b1cf049eedb702aea4e76cc98b64e1cd1ffdd11edb9b1398970188000701f501f49302000601f501951cb7210ad106001901f5010e8a02000503ab010601fa0118a4a8fec3b906000601f4010ab491c8c1bd06000c01ee0103bc85edc0bf06000601e801028ab6dba6d906000601e201798d9deed705000501dd0138c1f4ab8f05001901d80106e9938ccd05000a01d30102a386aeef05000501ce0101b6d2e0bd01aed0cfa9018cc998810182bb8e877cde948b59ba9af51c003901b6012e01001b01b6011beb010df70248ecfafbcaab0ad727a909860ec8feff8eef06cfdcd186e104edd4ffdaa5029ac9c5d7cb01a9c5dd81ad58e7c98cf328af89fa9d189c9fc9ab0889b598b907d880a88707919de2b102c8808dad02b0b4cbbb01c4e6bb9b7cde948b3cf0f5bf1de8dea710cdabd708d9a38904a19fe102afcfb16d86ad659abb208fd71edb9b13a3810c9bd106929f02f5e501d6b7689f35b31cb7210ad70a9b09bd0983038101e701a5694d372321150f0b07050301130df5010301ba00130101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1307,1,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0x11830200050601f10100050601e70100050601d10100050601bf0100052201b7021306130c180c0c070f0101170118090106060102140502000010b11d00050601af0100052101a90213090414043008023e09070104020101100510a70203000010a71c000506019b01000506018d0201000010850700050601ff0100050601eb0100050601e90100050601d7020100000fd5021c18041305442001070903010c050fd3020300000fbf0239041811141e08060d0101010c05022e00430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1307,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block11 (.nil))
      35 224 0x1387020e070e0e171c1502011818040805030101010101140513851b00051f01ff0100051f01fb02150c0110172a0205141c090703060e0512f70203000012c91a00050601c10100050601bd0100050601ab0100050601950201000012910700050601ff0100051f01f10219061911071202041102280d07120e0511ef1400052101e70100052101dd02020201011504180b7708051001081819100511db0203000011d31c00050601b50100050601ad0100050601a50201000011a302140c1305110729030301170e0b02070c02021205020000119102012300450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1307,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block12 (.nil))
      36 380 0x15c10201480821071807020d030a0515bd1100054501ad020b04021408140a091d181a0e08010e0515ab020c0d0106150713012d1b170a010602030301120515a90205000015a1023b0941071604080605040a05159f02030000158f020b07062e2f032910080501020c05158b5700051b01f7020a0921130108100f1326020e06010101100514f51600053d01eb021a180e0a0a0e070a0402011404170102070702030301160502000014d51f00054601cb0213090c0c0b0c01121e100c1e0e010e0514c90203000014a5020710193001130518050210020c0514a1020a0806223d1903060502060101010e05040000149941000506018b0201000014850700055601fb0213050c160f2e03100719040508080e0513f71400051a01ed0201a7050c0c0b0203031306160218010e0513eb1500051d01e7020d04032f1917011811040201090702040102120513e30203000013d91e00050601c1020100001395020a0c160417012b0203180b1006020b031005021b00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1307,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block13 (.nil))
      36 393 0x19a7020100001993026b0801043a021029031701190c05191800057e01198902010402110717011817010b071d0a010804010101140519831b00051b01f502130c01160217010d130d190218100504100518f31600052301d70100052301b1020d011e0c062d010216010118020905020601120518af02030000189f02010000189702081b0b0201180b0d1502010828090709100518913900052f01fb0204060101111809165c32020c0e0e0108100502000017c7020b190b196d081030090906010c0517c32a000549019f021807111008180e0901330a06030101011005179b02262217012906010b05080c0c02070f0110051799020500001797021a06220b181b1816050b020107010e0517930203000017874a00051b01ff021b070f7a0e08370d05020a0516fb1000051f01ef0201000016d90225190612060902060143030101010e0516d71a00051701ad02081301065405010c220203160c0516a90203000016830201000015e7020804022502080d21072b030e08010e0515e502033300450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block10 (.cons rankEight1155Head1213component_11Block9 (.cons rankEight1155Head1213component_11Block14 (.nil))))
      21 2307 0x80dd901ddbc87e9fb8f49e9ada3a9850c00060ddf01419eb69b809d0600060ddf0115dfbcdeaadf0e87c0e1afbf06b1fac3c49104acd8f9a2930290d3c196db0197e9dba0cb4fc3c8979526f9d2ba8d15d89fa99d3300050dde0107b5b9d9d70500060dd901a5dcb4cb0400050dd9010501d101dfa48f1ce2dbf71082dba70b004a0dd901eb010100000500080ddc01dde785e6d0c149f7d7a29aeb0c00060de20141ab8af58cd30600060de20115e3d8fcaef10e8a9e82ce9106b399a48c9f04adc4ffa2fd029188b6d9b50198879789c54fd2fff2db27819a8ce315dcba93d33300050de10107b6f1fcf90500060ddc01a695b5c50400050ddc0173e1eecd3aead7c11ce8a6d91085e9a910004a0ddc01d9010100000500080ddf01dee7ffdcd0d74aa2d59ef09d0c00060de50141d18983b1f50600060de50115f0add6bba70e92b5e6aa8706b6f5c5e4c904b08991a5bb0292a797a1c30198dfcac4b35081a785ad2797f184e515e98ad2f53300050de40107bb9ae6df0500060ddf01a7c0b8b30400050ddf0173e1eecd3b8cf1d71cf986ff108f93af08b8d9b11400050ddf01a6de9969edf5629fb30900380ddf01a5010100001c9f02000ad127a3098601e4c2dda3fca94c969f8bfee348c48488fedd43a8a8ff858b1896d6d8aa9f16b88dd581d90ec0e79bb2f906cc80afaeb704beb5f7b3c50299aae58fbd019cd4c3bccd5287da99d32898b3829b16b0d2e48b0884f0cd9f07d3d7bea102c6c7ea8b02af89c8cd01c3f7f2ed73e1eecd3ccedba91dd7fe8110c481d108d4b1cf049eedb702aea4e76cc98b64e1cd1ffdd11edb9b13989701a5000701d401f49302000601d401951cb7260ad106001901d4011c9e02000501d401f5020200080ca301e5c3d799fcbf4cc19d88d4950c00060ca90143cea78daaad0600060ca90116c4e2af8e8f0ec8feff8eef0c000701d401c0fa89b683029ac9c5d7cb019dacf6f7bb52b681aca528af89fa9d16bda3a3ad2000050ca80107d880a8870500060ca301b0b4cbbb0400050ca3017cde948b3cf0f5bf1de8dea710cdabd708d9a3891400050ca401afcfb16d86ad659abb0900380ca401f401000501d401cd02000add27af098601e6c4d18ffcd54cec9b85a9c74995f1ee95f943f4a59bcfcf18b1fba4dcd316d1b7899ac50ed196e2eae534000701d401c3be9bb8c1029be8a69fd9019e85aab2a952e4a8bef728c5e0f29f16c9f3e2cf088df9e3d307dca991ed02c9b8b0cf02b1dfcea901c5d583c939000501d401938fd51df9becd10d6d5dd08de94c304a3d28b02b0f9fb6dc3cf65d3a920a1dd1edb9b13adeb26000701d401f7b702000601d401d11cb7260add06001a01d401cc010200001b9902000ae527b7098601e7f0c982d29d4da5c380f0df49ccbb86fae144a6f88481a718c493d7d3cb16e2a881ab8d0edc8be7e5ad099e88a4ac9f04c6eeb3bbe9029dbbfcaac1019efb99d69153a287ad8f28e3ffbcf716dadf8ca70893fff2cb07e28a9ef502cbae8aa702b3c3d29101c6e8b9b17cde948b3dc0dd9d1e8fe9d510e38de508e4d6bb04a6eac302b2ddb36e95a7669f9120b9e51edb9b13bca301a5000701cc01f9cf02000501cc0135f91cb7260ae507001a08fc019801020000000af727c9098601eaf3b6e4d2df4ea6bcf6f0f54ac79fdeddcb18ed8aca9f991788a68fd0af0ef4d392f98f09f1a2cfebcb04fc9bdbd38502a1989e82eb01adc1dee88d5af1d69e9329a884a4fd18e4e8fccb08a1cdd49907ef84dca702cfd6f48d02b7c4dadb01c9b492bb0185c282a74391b0e91ec28ac712a7d39109cbd08f04f4d1bf02b6dd916fcd8d67c9db20eff71edb9b13dce1019d000705c301fec501d6b770a936d31cb7250af70e0019029b011aab0101000019f3020404100d09403c0506020a0519f102051b0119012d0f0a1c07010c02010e050429002407db011eeb02000aa726f9098601eed0ee94aeb94fc5cfb1ba934bdee496dbad46a5c3e6edbb199fcc87c98f17b796ccf9e90f92fab7df8906f1ac8288a704d7eaf5e59502a5e480d88d01a3cbdaa79d55d8b5b38329fc808ccb17afb1bcbb08b2b39c8f07e590bee902bcbdf39d6b000601d401bdf1f8ab04000901d401e2dbf703000501d401b297b9048e8d9102a4fae1699c9d61d3cb1effa71edb9b12ccb108b9ff05d9d902e8d523000601d401c31cb7260aa706001a01d401ea01000501d401d902000aa926fb098601eeff96c0a0f74fd587c08afd4bedbde6e7c346b3968d86d519a4bfa2a2c117bbdcd9d7c70f95f2e1aea706f2d789aca904d8dfabc4db02a69d838ee301a3ebbab5d355e9869c8d2a8492ddc517b3f687d508b483dfc107e6d282c702bcfba9d36a000601d401be96e5e57cde948b3edca2c51ce8a6d9118dc3cd08b3e7f7048ef39f02a5b3cf69b0d361e6c51f85a91edb9b12cfff08bbd105d9d902e99b01c781689f33cd1cb7260aa944001a01d401d8010200001ea502000aaf2781098601f08a8fc3f8b15083afebfdbb4c99cad78c8546dc8cffd2a319b398f2aed717c9aefff0e10f9edbde9c8106f6d89f98af04dbbccce3ad02a7c88ab2e501a4cadae0f5569af8d7ab2a9ccad0b317c1c3e9a308b8f5a9d707eb96cde102beb3ccf570000601ec01bf85ae937ed2bcdf3fd78fb11cf986ff11af849914000501ed0191a5c902b8e58b69edf568a1d91f97af1edb9b12dae916000701ed01eaed02000501ed0133eb1cb7260aaf07001901ed011ea4010200001c9d020e02110718181602110710060f04070110051c9702030000000ad727a9098601f7a8b6b1ea8952b89290ce834ebfcb98ffbd48ecfafbcaab1a959988aabf18a4a8fec3b90fd9c29eccd909f9d5b78ca904edd4ffdaa502b0bcbaf89d01a9c5dd81ad58e7c98cf32bbfbfa3bb189c9fc9ab08d9bfedbf0889b598b902c8808dad02b9cdacd901c4e6bb9b0182bb8e8741cce9891de8dea711f285b108faf2d304a19fe102b8e58b6d86ad68a1d9208fd71edb9b13a3810c9bd106929f02f5e501d6b7689f35b31cb7260ad70a9b09bd0983038101e701a5694d372321150f0b07050301131bf3010100001bcb0208080a140301180e0a170111041b060f010312051bc902410711060118300e0a1a020e06010e051bc7020500001b97020100001aab0201000019f102111917010618240e050605070c050202c100270101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_11Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,1,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2689 0x118b02000e932ae10986139f96e1d6c708dfd095908906b587cb9ced02f59adcb08301dff6b7b6b575a5d3f1eb35a8b1e2a51ffed187e30ad4f0ada10a93cee79f09b9ecdd9503b19aa2b50393a49f8701b9d4b3a97692e6bd5900090deb01f0b39b03000e01b50183b560bbfb2ac7931ecf970b000f01b201080497019301001901b201118a02000508ae01f902000e9f2aed098613afbff49aa308e785e3aeed06babffc88e102f7d7a18fcf01e1b4adbcc9768991dcd735d5cdeff92099e1f6af0addf5fce50a9c9d89db09c1eeeea903b489d8c90395faa4e301baf1ef8d6edbc457000515c6010501af01e9eb02000e0de90190fdc955c1b72aeb9f12afc10c000b14ab01090dec019f01001a01af01f801000608ab01a72af5098613bab0d5f28b08ebfeecee8506be909cd0d902f9aaa4a4d701e2b2fc968176cbbaf99f35f3e0ceb120abed95b70ae3f9dcbd0aa1fbf68309c79af9e103b5fed2810397dea8cb01bbdaeca56f99dcc33a9fe19d1ab0b2d10ff1b1e560000d01b30191cf8155c1b72b83a712b8a30c9bd10692e102e4a501d6c918000805cd01a701001a01b601ed01000a02e801b72b85098613d09299a1db08f5f0ffecb506c5b0dde0c902fcd0aacee701e4b099c8f177d08db2af36b0868ba120d083d3c70af0819bed0aadb9ced309d1f390d103b9e8c4f1039ba6b09b01bdace6d570968d933ae0f4cd58000501b20183949503000d01b20192f1f160bbfb2bb3b71ecf9712ccf30c9bd10699d102e4a501d8b91b000801b201b701001a01b201d70100050f82010ec52b93098613e397c49bb108fec4f0baff06cbdd96debb02ffc1d093d501e68de3a5b378c495c4ad36e4e6f0c320efd7a9f50afac7e3a70ab7bfcc9909dba0a4d303bd9599b3039eb5b6f101bee4c1df7182f7d93b99f5c759000501b60192da9f03000e01b60180b360bbfb2bddc51ecf9712def90c9bd1069fd314000501b6018b01000801b601c501001a01b601c5010103000606ef01000ecb2b99098613ebac8dbd9f09829fd7cab106ceb9af94b50380dff2c3bb01e6ecdea8bd78f5f4b9e336fbb4f7ad20fd9fe19b0aff8acb890abbe6ddb709dfa1ad9d03beccf4bd039fe0b9df01bfb39fd171b1c9f73bb2ace95a000501af0199af9103000e01af01bdbd60bbfb2befcb1ecf9712e6d70c9bd106a29d02e4a501dae51a000601af01210ecb03001a01af01bd010005048a01b902000ecf2b9d09860984dc9ca9fd06d0a1bfb8b10381c9b48dff01e7ac85d5997997898887378abea6c92186a5b0df0b828cbaf50abed693cb09e1f7b2f903bfc7b19903a0d2bbd301bfe7de9d71d0d68b3bc2d1d556000501af019de7dd03000e01af01e69960bbfb2bfbcf1ecf9712ebeb0e000b01af01a101000801af01cf01001a01af01b80102000010b702000ed12b9f09860985fabed9e306d195c7caaf0381fe94f3a101e7cbd9abc779a7d3af99379282fe97218ae898c10b83cdb2eb0ac08deed509e3a2b5e703c084cfc703a18bbccd01c081fdc371e09c953bcae48b5c000501ac01a0848303000d01ac0194fac760bbfb2c81d11ecf9712eeb50f000b01ac01bf01000801ac01d101001a01ac01b601000605c101d52ba309860988b783b9af06d2fdd7eeab0382e7d6bde501e88b80d8a379c8e7fdbd37a18cadb32193ede8850b86cfa2d70ac2fda4e909e5f8bbc303c0ff8ca303a1fdbec101c0b6bc8f71ffa8a93bdb88f752000501af01a4bccf03000e01af01a3a360bbfb2c8dd51ecf9712f3c90e000a01af01dbfb02000801af01d501001a01af01b101000505c101af02000ed72ba509860989d5a5e99506d3f1e080a903839cb7a38701e8aad4aed179d9b2a4cf37a8d185812198b0cfe70b88909acd0ac4b4fff309e7a3beb103c1bcaad103a2b6bfbb01c0d0dbb5728eeeb33be39bad56000501b301a6d8f503000d01b30195b7d160bbfb2c93d71ecf9712f6930f000a01b301dc9902000801b301d701001a01b301ae01000901b301a302000ee12baf0986098fecd1d89306d8b688da9f0385a49b9db101e9c8f6deb77aaca5e8a937cea8bb8721aefed6d10b8fd4f29b0acbcbc7a509edfaccd703c3eec2b703a4d3c49d01c1d3f7f372dccce552000901b301b1e6b303000d01b301969db760bbfb2cb1e11ecf971383850f000a01b301ddaf02000801b301e101001a01b301a20102000001070081109502000eed2bbb09860997a29ff6f706ddeeb9c6930387e0dffcfd01eb86ece4cb7b8fe3d39537fbc4c8db21ca8fc59d0b98dac1df0ad499e9e109f5fcddeb03c6ddf8cb03a7a9c9f901c2f1b3d773b9f1a15c000901ac01bf909708a593c907000a01ac0197cb60bbfb2cd5ed1ecf971392c10e000a06bf01dee302000801ac01ed01001a01ac019401000502d5010ef32bc10986099afd8786a906e0cad1fc8d0388ff82ace301ebe5e7e7d57bc1c2c8cb389292cfc521d7d7fcc30b9d9da9c10ad8c0faff09f9fde6b503c895d3d503a8d4cce701c3c091c973e8c3bf4f000901a901c5e58908a5d0d307000901a90197d4d560bbfb2ce7f31ecf97139a9f0c9cab12000701a901dfbd02000601a901200ef303001a01a9018d01010000108702000ef92bc7098606e3a6eab287038a9da4dcc901ecc4e2eadf7bf3a1be8138a8e0d6af21e5a0b3e90ba1e091a30adce88c9d09fdfeeeff03c9cdaedf03a9ffcfd501c48eefbb749795dd52000901a601ccb9fb08a8fc9907000901a6019891df60bbfb2cf9f91ecf9713a1fd0ca1a112000701a601e09702000701a6010ef902001901a60110860200060588018b2bd9098606ebbbb3d3f5038df88bebfb01eee1d3f3fd7d88be9ea338eccaeaed228df9d9db0bafa8c8c90ae9ddbff70a8a8288dd03cdf4bffd03ae80d89f01c5fb899175a38cb748000901a601e0b8d108b2feeb07000a01a601c8fd60bbfb2db08b1ecf9713b9970cb08311000801a601a501000801a6018b01001a01a601f101000504f6010f8d2bdb098606ecafbbe5f3038eacecd19d01ef81a7caab7d9988c5b538f48fc2bb2292bcc1bd0bb0e9c0bf0aeb959b810a8bad8bcb03ceb1deab03aeb9d99901c695a8b775b2d2c1490009019e01e2d4f708b48dad070009019e0199ddab60bbfb2db68d1ecf9713bbe10cb1d5120007019e01e2c3020006019e011f0f8d03001a019e01ef010100000fdf02000f9d2beb09860391d2f2fbad01f0fec4fd9b7e9ddafec539b0b4ffab22b6d2ffcd0bbcf0ffef0af6d2f3d1340007019e0181e0e901c7e7a2e776af83910c0009019e01f4b7a708bd81bd07000a019e01809b60bbfb2de69d1ecf9713d0b10e0014019e019d01001a019e01de010200000fdd02000f9f2bed0986039287d3e0cf01f19e98d3c97eaea5a5d739b7f9d6f922bb95e7af0bbeb1f7e50af88acedb340006018f01b2bae1e301c881c28d76bec99b0d000801940110f6d3cd08be8fff0800090194019b94c960bbfb2dec9f1ecf9713d2fb0f00120194011d0f9f03001a019401dc01020000000fb52c8309867fe4d6d49d3a8aed9ad322ecf4dce50bcefc9ef70b87efb8c906e6bd86f103d7fabdc302a294acfb01caa29aaf5eb28ca73a8488ff1ab0b2d1118f8aef08caafd503e2abe702a1b3f1019cf4c360bbfb2eaeb51ecf9713efa90c9bd1068feb02e4a501d5e36ffd32f31ec51c0fb50a9709bd0983038101e701a5694d372321150f0b07050301130fc50101019700430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block16 (.nil))
      22 1706 0xdbb2a8909861ec1e7f99bd912a7beaf90cf08a99cacd981068d94e585c502e389b9c8ab01d585d5decd6fcc8eb7d332dce3d3bd1eb7d5b28b0a92c790d909d4bbbfe744000601da019c93eacd01e69b938970b3fa953af0c68b11000501da0187b68303000e01da0183cd55c1b728bebb18a5bd0b001401da01bb01001a01da019901000501da010d121c022106011a160203090a0102100000001f0417150b2801191706070d0c20000b01dc01c52a9309861ed8bdc4dda712b58ba99eb108afb3d8c7ff0691d98ddfbb02e5919dc2d501d6a3f88eb3709f81fbad3382bb89c31ecea3b8f50a9a8be8a709dbd2879906e6bd86f1039ec682b301e7c695f77187baeb3b9ca4f559000501e10193acfd03000d01e10189e9b355c1b728dcc518b7c30c001201e101200dc503001901e1011287010100001d2a011e15010101042c031401010e0000000512060f0930032805050601090201011029000b01dd01cd2a9b09861eeacee7c4ff12bffc8af69908b4ace287970695a9aea7b302e6e4a0d7dd01d7a2c6e7eb70e1ab97f533a0cde7fb1ee0aed7fd0aa08fc7ff09e1b0f3c1098b8af98b03a0bafbeb0383d8fdd901b2bdebf771caa1e35a00090395019cf2c503000e01dd01baeb55c1b728f4cd18c5fb0b001406c801cd01001a01e001f90101000002030b1101180e180901301005010214000504f8010d6004020f09150115060a0b000a0bf8010dd32aa109861ef89be1d2e112c890d4988708b887c996c9069885c6ddad02e882c387c301d881c1eaf571938a8dab33b79beee51eedf78fa30aa4d2afe109e5d884df098f8c81d503a1f2d6f503858480c701b38cc9e971fcaefd3bd9c3a35f000501b801a486db03000d01b8018af7f560bbfb2986d309001a01b801d301001a01b801ef01010000000dd92aa709861f85e8dbe0c312d0a59db9f508bbe2b0a5fb069ae1df93a702e9a0e5b7a901d8e0bcedff71c4e982e133cde9f5cf1efbbfc6c90aa99597c309e9ff95fd09938d8a9f03a3aab1ff0386af83b501b3dba7db72aebc9761000901cf01ab9af103000e01cf01b4ff60bbfb2998d908001a01cf01d901001a01cf01e501010000051e0c3102031826020305010c12000701e40111db02000ddf2aad09861f93b5d5eea512d8b9e6dbe308bfbd97b5ad069dbdf7c9a102eabf87e78f01d9bfb7f18971f6c7f89733e4b7fcb91f8987fdef0aadd7ffa509eea6a79b09978e92e903a4e28d890387da86a301b4aa85cd72e0c9b15f000901e101b2af8703000d01e1018bf28960bbfb29aadf09001801e101220ddf03001a01e101da0102000008020618170101900c1c0b0c0a0c000000110e1d18260913040a0f01030903090110270007078e01010700810000000df12abf098612f0f7c2c1ad08cacdcce3c306a5d2c0eb8f02ee99eef6c101dbdca8faa7738be4d8b934a8a290f71fb1e1a3e10abba0b6cb09fb9bdaf509a391acc703a9899ea7038bdb8eed01b6969fa373f6f0ff5c000901b501c7ebc903000e01b501a9a760bbfb29e0f108001a01b501f101001a01b501bd010005049c01b502000df72ac5098612f98c8be39b08cea8b3f2f506a8aed9a18902efb891a6a701dcbba3fdb173bdc3cdef34bef097e11fbfa9db870abfe39ead09ffc2ec9309a792b59103aac0f9b1038d8691db01b6e4fd9574a8fe9958000901b501ceffdf03000d01b5018de6b160bbfb29f2f709001a01b501f701001a01b501b40102000011af02000dfb2ac9098612fec4bccf8f08d0e4f8d2c106aa96e9c58502f0a1d2f0eb01dcfacbaa8d73ded89c9334cdf9c6fd1fc8afaacb0ac2e58e990a82b2a2a709a9e8baed03abbbb68d038df893cf01b799bbe174cab1d55e000901b201d3e2c303000e01b2018f8d60bbfb29fefb08001a01b201fb01001a01b201ae01000502e7010dfd2acb09861381a0d5858908d2839b82a706ab8af1d78302f0d6b3d68d01dd9a9f80bb73efa2c3a534d5be9ecb1fccf292ad0ac4a6868f0a83e9fdb109ab93bddb03abf8d4bb038eb194c901b7b3db8774db8bb355000901b501d693f503000d01b5018ea3bb60bbfb2a84fd09001901b5010dfd02001a01b501ab01010000119902000e892ad709861391c9e7c8e508d9b8e9a18b06b0c3a2c2f702f392f8b5d901ded89586cf74d2e0ae913582daac9f1fe88380f90acdabd5d30a8cb89fed09b395ceef03aee88acf0391879aa501b8d196eb75bfa5e73a8488ff1ab0b2d110e4bca108a593c903e2abe702a1b3f1018f9dcf60bbfb2aa9891ecf9712afc10c9bd1068feb02e4a501d5e36ffd32f31ec5210e890a9709bd0983038101e701a5694d372321150f0b07050301131198010201b8002b0101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block17 (.nil))
      26 1925 0x13f302000cd529a309861cdacbddb1d7119ce0d1d18107ea94d3d3af05def5c5f0ab02ce86f19be501c8b7aaaaa368fec0ebbd2fdcb4dfb31cd186868509c5d7acd7098ba29ae908baf5cdc30383e0dea302e8fcc4c101d8cadca769e099db3a8488ff1ef8b1e167001101e50180f5a355c1b7268bd516edb30c000701e501a1f502000b01e501d501001a01e501f2010200001c0602181c140f07010710020f09031610000000020219150317015a0c100101061205131801122c000a0efb010cdb29a909861ce898d7bfb911a4f59af2ef07edefbae2e105e1d1dea6a502cfa593cbcb01c996a5adad69b09fe0f32ff382e69d1cdecebdab09ca9a94b9098fc9ac8708bef6d68d038598b9ad02eaa7c7af01d9b1aae96a92a6f55b000501b50187868f03001101b50181b2ad55c1b7269ddb16f89d0c000701b501a3bb02000b01b501db01001a01b501e30100050ef6010ce529b309861cfeeea3818711b2c29580d107f486e6d1df05e69687809b02d1acf7c5f501cab4c7dd936a8393a4cd3098da9ca31cf59cc49509d1deec870996dff3b908c5cde4b30387cad19302ecc4cc9101dadcadd76ae5e7cb5b000501b8019fbdb103001101b80182989355c1b726bbe5178aa30c000701b801a68502000b01b801e501001a01b801cb01010000139f02000cf929c709861dac99ba84a311cddc899c950880b5beafdb05ef9ed8b48702d5bcbfbac901ccf18cbcdf6ba8faac8130e48988af1da2b8d1e909e0e89ba309a58d829d08d2fc80ff038caf80df02f0fed5d501ddb2b3b36c8ce8f764000501b501d0abf503001101b50183e3df55c1b726f7f917aeaf0c000701b501ab9902000b01b501f901001a01b5019e01020000000cff29cd09861db9e6b4928511d5f0d2be83088490a5bf8d05f1faf0ea8102d6dae1eaaf01cdd087bfe96bdad9a1b730fad78f991db081898f09e5ab838509a9b493bb08d6fd89c9038de6dbe902f2a9d8c301de9981f56cbef69161000501cc01df80a303001201cc01a0e955c1b72789ff17b9990b000701cc01acdf02000a01cc010cff02001a01cc01910101000003060f0912240f09390103060c12000801ce018902000d8329d109861dc2ef85c5f111dba983a9f70886ccea9ed905f3e3818dfd02d7c4a3b4f301ce8faeecc56bfbedefdb3189e0beb51db986d8d309e8acf2f109aca3c9cf08d9d38fa5038ee198c502f39bdab701deddb6a16ce0a9cd5e000501ce01e8e39703001201ce01c9c555c1b727968317c0b50b000701ce01ade302000b01ce018301001a01ce0188010200000a14181137210b0305020c04010213000807c001138502000d8529d309861dc7b3ae9fe711de859bdff10887eb8ccebf05f4d7899ffb02d7f9849a9501ceaf82c2f36c8cb896ed3191a596831dbdc9c0b509e9edeae709addba4d908dafe9293038f9eb6f302f3d4dbb101deffd0b76cf183ab3a8488ff1fedd4d167001101b80184ddf355c1b7279c8517c4830c000701b801aea502000b01b8018501001901b801138402000501b801d302000d9d29eb09861dfde796d6ef11fed7c0e7a90896d6a98c8705ffc7eaf7e302dcf28dd9ad01d1aaeecf9b6dd3b3ecc531ebddb1ab1df3eb9dcd09fbf989ef09bef7e9d108eb82b4bb0394fda39b02f980e6e901e29a8abf6eb9b8935e000501b801a8a68903001201b801d29b55c1b727e49d17efab0b000701b801b4bd02000b01b8019d01001a01b801d201000501b801cb02000da129ef09861e86efe88adb12848ff1d39d089992edebd30681affb9bdf02dddbcfa3f101d1ea95fbf76df4c8bae931fae6e0c71dfcf0ed9109fefaf9db09c1e79fe508edd8ba970395f7dff702f9f2e8dd01e2debeeb6edaebcf3a8488ff20b288fd0fe9eb976a000d01b80186faf755c1b727f0a117f6c70c000701b801b5c102000b01b801a101001a01b801ca0102000012c702000da329f109861e8bb490e4d11286ec8a8997089ab1909bb90682a483addd02de90b0899301d289e9d2a56e8592e1fb3282abb8951e81b3d4f30a80bbf1d109c39efaef08ef83bd850396b4fea502faabe9d701e380d9816eebc5ad3a87c8f320b6fab70feae5ab70000e01b4018fa555c1b727f6a317fa950b000601b40103b68303000901b401210da303001a01b401c60102000001070081000dad29fb09861ea289dca69f1294b98496f908a0c8bc8ab70686e8ac87d302e0989483bd01d3a88c828b6ed886a5d532a882ee9b1e9881dbdd0a8880c99f09cab5c2a14d000601de0198e7968b01e4abdbef6fbf86833ab3a7dd20cfb1d90ff6dca519000d01de0187f58b55c1b72894ad188c9b0c001401de01ad01001a01de01b3010100000c051603041406081d051816040a0a01010112000000020109182a2129030105070804010e2a000a01b7010db92a8709861ebda3d0c1e312a4e296dad508a7fe8aa99b068ca0dcf3c702e2d4d8e38901d4e682889f6fbbc490c132d59efbef1eb392caa90a918698e309d383e4dd06e6bd86f1039bd6cc9f01e5f8f8f370a3a0b73ae7e6a91ab0b2d1108584d108a593c903e2abe702a1b3f10188ef9f55c1b728b8b918a1ef0c9bd1068feb02e4a501d5e36ffd32f31ec5200db90a9709bd0983038101e701a5694d372321150f0b0705030113129d010101ad002b0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block18 (.nil))
      28 2065 0xc9128df09861bc0b8f5c0ab10c0a293a6cd0be4e1c4d2b707c08fc2faa305c08bb18cef02c08596a8e101c0838db28764cae2b8d92ddc95bcd71bb7a6be810992b7bfab08dabc82954a000601b901f3bed68704000701b9019aee8303000901b901a1d6930acecbcd07000501b901d8f7a77bc1876dbdb324bf911ecf9715f2d712000701b901a8d302000601b901d51ec5220c9106001a01b901ad010006038c019728e509861bce85efce8d10c8b6dcc8bb0beacbd4b3e107c3eaaa89d505c2e7c9c2e902c1a3b8d8c701c0e288b59164fcc1ae8f2df2e3c3c11bc4eef5a70996faa78d08dee393b348000601d301f4f6b19104000601d3019fe9cbf504000901d301abd8e50ad3ebbb07000501d301daa1f17bfe916df3c524d1971ecf9715fdc112000701d301aaa502000501d3013cf31ec5220c9707001a01d3019b010100000b0d11040306240c150330050f0103011016000b04e2019f28ed09861be09792b5e510d3a7bea0a30bf2aebee09907c8e3b3c8ed05c6b7ea8ae102c2f6bbedcf01c1e0d78ec965beeacad72e90f6a1f91bd6fa94af099cfe86e508e4c1ffdb48000601b901f6ebaac904000601b901a0d2c98d04000901b901b986fd0adaeba307000601b90185a97ccfc96ebbdd24e99f1ecf97168bf911000701b901acbd02000601b9019b1ec5220c9f06001901b90115830200050de7010ca328f109861be99fe3e9d110d8dfef8c970bf69ff3f6b507cb9ff8a8b905c89ffaaedd02c3dffdb89301c29ffebba565dfff98fb2e9fffd1951bdfffe3f3099ffff6d108e7b1b5ef49000601d801f7e5e7a504000601d801a18787d904000903a901bfde890adeab9707000501d801dcf7857cf8a56edfe924f5a31ecf9716939512000701d801adc902000601d801af1ec5220ca306001a01d801050cae011b1f0217012d021201060f09020a08051011000501d60101070081000014e102000cab28f909861bfbb186d1a910e3d0d0e3ff0bfe82dea2ed07d09981e7d105cbf09af6d502c5b380cd9b01c39ecd94dd66a2a8b5c32ebe92afcd1bf28b82fb09a683d6a908ed90a29753000601d101f9dae0dd04000601d10196d8f09b4bc5acf922ab94b714cd8ca10a85f6b514000501d101dedabd7dc9dd6fa881258dab1ecf9716a1cd12000701d101afe102000601d101d71ec5220cab06001a01d101e0010200001219040e350116021503130203010e14000b01cf01af28fd09861c84b9d8859510e98981cff30c81f493b98907d2d5c6c79d05cdd8ab9ad102c69cc297df01c3ddf4c1b966c3bd83e72ecd9bdee91bfb90d2bf09a985c69508efffd8ab48000601cf01fad59db904000601cf019789dedf04000901cf01d3e3ad0a8997b107000501cf01dfcc997df2b96fcc8d2599af1ecf9716a8e912000701cf01b001000607ac013deb1ec5220caf07001a01cf01d50101000007341c0b01330b02090201010c12000b07ba01bd298b09861ca497f4facf10fc8eacc9c90c8fc18dc6eb07dba9b795e705d484e498c302c98de7dccd01c5bbbe9dfb67b7c595e52f81fcc48b1c9ae4a8ed09b3cc8dcf08fa85d5f148000701bc0181f1fb03000701bc01b4e1cd03000901bc01eb94970a94cae307000501bc01e2da9b7f80fb70cab725c3bd1ecf9716c28b12000701bc01b4d702000601bc01b11ec5220cbd06001a01bc01af01000502ef01a502000cc1298f09861cada0c6aebb1181c6ddb5bd0c93b2c2dd8707dde5fbf5b305d5ecf4bcbf02c9f7a9a79101c5fae5cad767d8d9e4892f9185f3a71ca3e9f8b109b6cdfdbb08fcf58c854c000501b30102fefcaed705000601b30198e5d09104000901b301f1eba30a97ebdf07000501b301e3cbf77fa9d770eec325cfc11ecf9716c9a712000701b301b5e302000501b3013ec51ec5220cc107001a01b301a401020000000cc7299509861cbaedc0bc9d1189dba6d7ab07e1c0e384e505d8c98cf2b902cb95cbd6f701c6d9e0cde1688ab8d9bf2fa7d3fa911cb1b2afd709bb90e59d09819c9da349000701b601b489e103000701b601aef5f703000901b601fbedf50a9cdd9907000501b601e4f6c17fe6e171a4d525e1c71ecf9716d49112000801b601a701000b01b601c701001a01b6019501010000149102000cc9299709861cbfb1e99693118cb7bf8da507e2df85b4cb05d9bd9584b702cbcaacbc9901c6f9b4a48f689b8380d12faf98d1df1cb5f597b909bcd1dd930982d3f8ad06e6bd86f10380f1a88f02a294acfb0199c7ad994f9197f329b9e1ed14ff99bb0a9eadd705a3a3dd02e5afaf7ffb8f71b6db25e7c91ecf9716d7df0187000701b8019ee902000b01b801c901001a01b8019001020000148702000ccd299b09861cc8babac9ff1191efeff99907e59bca949705dba5a5a8b302ccb3ee86dd01c7b8dbd0eb68bc97cef52fbea280fb1cbefae6fd09bfd3ccff0985c3aec108b5c9c28b0381ebe4eb02e798c0d901d7c1f3cf699db2e364000501d901e4ebf903001201d901a3eb55c1b725f3cd16defb0b000701d9019fed02000b01d901cd01001901d9011486010200000c080a0608163b01320a05080c0000001e24151f0106250603160a21000a01bc010cd329a109861cd687b4d7e1119a84b99b8707e8f6b1a3c905de81bddead02cdd290b6c301c897d6d3f568edf6c4ab2fd4f087e51cccc39ea309c496b4e10989eabfdf08b9cacad50383a3bff502e8c3c3c701d8a8c29169cfbffd3a8488ff1ef3c0a70fe9eb9708a593c903e2abe702a1b3f10180e0f555c1b72685d316e9e50c9bd1068feb03a1b301d5e36ffd32f31ec5210cd30a9709bd0983038101e701a5694d372321150f0b070503011313f7010101b2002f0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block19 (.nil))
      27 2755 0x10401010400060b89011d13220e240c3030480d0b0116000000041413275d3606180604050a0c1d000a0d86010601ed0119ebadfcbe810fc0b597bee70b89b8a388a5078680f3b3e90595bcb2bfcd03d8bdb6adb724000601c901029bbeba9ba106000601c3010180edebf58f06000501bd013c91909d8705001901b8010508e5010a01b3010513af010501ae0101c2f894b101ae8c9afd0a003d01a4012b01001b01a401188b010c87024dc289f5ba830bb32881098602acd5d191a301b4b3b0d7955ebfbe898b2af9f9a78519e2e2b18308cbcbbb81089781c9bf07ced8e5f502dd80c39502c4f2f7a701d1b3c1f37cada5c740fdb1bb1fdd91df11dcb0b309a499ad04c494e902c486f57484956c82a722a4b31ecf9714c98576000701d4018ef902000501d40138ff1ec51e0bb307001901d4010c8502000502f2010601d9011a86c7f0d9c50fd0deaa82c30b958cc2caf9078db6c1d2cd059af4e3abc103dcaeebc3d302af9295f0ef029de8f3dbe530000601a9010181f5c09e8b06000501a3013cd0b7c9e3050065019e01270bbf03001a02f201d7010bf3024e93d7d28ccf0bbf288d098601b5f1a6dda95fa2fbf3f72ba795b4d919fdf39fcf08d4d18ac5089fcfebfb07d6daf78902dfeff9a902c7c8fd8301d38ffbff44000501d401c1e5e71ffec59b11ef84bf09adfca104c8f7cd02c6dc8974fea96cf48322c8bf1ecf9714ded926000701d401929d02000601d401bb1ec51d0bbf06001a02e701eb01000502e7010601d9011a9d9dbc9b930fdeaba490a50b9ee887c2bf0793cdedc1cb059fb98c85b703dfcdad969502b199f9eb99029fe1cea6f301b78fc98d8f0182e6c6c09d5ff5efb7d13d8598af85460065019301270bc903001a02ec01ad010bdb024ed7d8b4d1b90bc9289709862bcceceadf1a94c1a6b908dc95e29308a6e6b3ad07ddb285af02e2a2918f02c9e681e501d4c7d7897cada5c741fae6e1209ab08d11fecac909b68ed704ccf4cb02c8f8af75e48f6dd2e522e6c91ecf9714f0df64000701d90194fb02000601d901ed1ec51b0bc906001901d9010bd601030000000bcb289909861aa1e1e4f5890fe187bcc69f0ba0e0e28dcd0794ec8ff1b105a0ad9497b503e0a0a0d9ef02b1cedad0bb02a093ad9ca901b7af9ce3bd0182fd94c7876086b9dee33d8fdef6bf2bd4b1c2ad1a99848e9b08ddd6da8908a89e8eb707dedd889d6c00060acf01e2dfafbd02ca9f82df01d4ecb68b0e0005029d01869a93209ff8d71281d8cb09b7df9504cddab102c9b19d75f8bd6de5df22eccb1ecf9714f4ad260007029d0195c1020005029d0139f71ec5280bcb07001a029d01a5010bd5022503010611030d03050d0f00052801100706130114050bd10900060601020100050101010402040601220102043901010104010102030b04013e010224050bcf02061f00060d9901000bcf289d09861aaaeab6a8f50fe6bfedb2930ba4d297a3e90797a8d4d0fd05a295a4bbb103e1c687e1a302b2b89c9aff02a0f6eb879501b7eec490990183aab0d4db60a7cead873da4ec85b32be3baf1c91aa289dddf08e0d8c9f508ab8dc4cb07e1b38df902e3d9ec9902cb9184d301d5b5f48f75000501fa019d80f720ab89eb1287f4cf09bb809104cfa5fd02caa2f976a1996e8bd322f8cf1ecf9714fbc926000701fa0196cd02000601fa018b1ec5270bcf06001a01fa01950101000002051a01018a1c020c05022a03081300051201381a0312030f03050118030312010e000c06c401d1289f09861aafaedf82eb0fe99c85e88d0ba6caf1eef70798c6f780e305a389accdaf03e298fba4fd02b2ecfd80a102a1a8c9fccb01b88e97e6c70183c0fedbc560b898d4992beaffc9971aa6ccc5c108e299c1eb08acc59fd507e2de90e702e4978ac702cbca85cd01d5dad3916e000501cf01a8b4a920b0d2b5128b82d109bcd0cf04d08be302cadbe776b5c76e9ecd22fed11ecf9714ff9726000701cf01979302000601cf01951ec5260bd106001901cf01178d01010000000bd528a309861ab8b7b0b6d70feed4b6d4810baabca78593079b83bbe0af05a4f1bcf1ab03e3bee2acb102b3d6becae502a28c87e7b701b8cdbf93a30183ee9ae99960d9ada2bd2bfa88f8b31aafd2958508e59bb1d708afb4d5e907e5b496c302e591c7a302ccbc87c101d6a4919576000501cc01bf9b8d20bbe3c912919ed509bff1cb04d1d7af02cbcdc376dea36ec4c1238ad51ecf971586b326000701cc01989f02000601cc01a91ec5260bd506001a01cc01fd0101000016e702000bdb28a909861ac684aac4b90ff6e8fff5ef0bb0a6b6e6bd079edea2efe105a7cdd5a7a503e5b7bcf7bf02b4f4e0facb02a3a1a4c7d901b9acba96ad618b8c97f32c90d6ff9d1abd9accab08e9de99b908b3dbe78707e9b59f8d02e6c9a2ad02cde78aaf01d792ae9b7cada5c742e1b5a320ccbda7129ac8db09c4e38504d488e102ccf88d779bad6efdaf239cdb1ecf9715919d019d000701c20199f102000501c2013ac71ec5250bdb07001a01c201e60102000016bb02000be728b509861ae19e9edffd10879292b9cb0bbbfad6a99107a693f18ec505ad8686939903e9a8f28ddb02b7b1a5da9701baeab09cc161eeca82df2cbdf38cf11ad8abbaf708f2e3e8fd08bcaa89c302e9b8d8c102d0bd908b01d8eee8a701909a999748a4f88d20edf0e313dbc3d50aa9eccb7c000501d701cfcda17895c16fef8b23c0e71ecf9715a6f112000701d7019d9502000601d701831ec5230be706001a01d7010506aa010d130701220e5a2c2002020c090d000c0399010bf328c109861afcb892fbc11097bba4fda70bc7cef5ebe507adc9bfada905b2beb6ff8d03ed9aa7a3f702b9edeab9e301bca8a6a2d562d287edcb2ceb8f9ac51af3bca9c308fbe9b8c108c4f8abff4f000601c201eca88ed504000601c20191ace4e348eeb691218fa49f13efc8f90ab4aca714000501c201d2a2b5798fd570e0e723e4f31ecf9715bcc512000701c201a0b902000601c201bf1ec5230bf306001901c201168f0101000015f502000bfb28c909861b8ec9b5e39910a2ac86d58f0bcfb1e0989d07b2c2c8ecc105b68ed7c78503efe5f5b2df02bbc0edceeb01bda6f4fc8d6394b18a932d89a1f8fd1b85c7c8cb0981ed989908cad798a759000601d101ee9d888d04000601d101928ec1eb499fb4e921a5c6c713fcf7910abbac8f14000501d101d485ed79e18d6bf6f123fcfb1ecf9715cafd12000701d101a2d102000501d1013be71ec5230bfb07001a01d101f40102000005010f03160205222118111c02020e14000a0380010c8728d509861ba9e3a9fedd10b2d59998eb0bdb85ffdaf107b9f8978ba505bbc788b2f902bdfdb2aeb701bee4eb82a163f7eef4ff2db6be86d11ba0d8b797098af2e7dd08d3a5bae349000601c001f18cbea104000601c00193a18db749e8f2ed21c6fa831490fcb50ac5ebeb14000501c001d6db817adba16ce39524a1871ecf9715e0d112000701c001a5f502000601c001a31ec5220c8706001a01c001cd010100000107008115bb02000c8d28db09861bb7b0a48cbf10bae9e2bad90be0f08fbc9b07bdd2fe9ad705bea3a0e8f302bf9bd4de9d01bfc3e685ab64a9cdeab52dcd8c8dbb1baea0eebd098fb5cfbf08d7cccc8106e6bd86f102f2c499ab02a294acfb019ee6afb74f9197f329b9e1ed149aff870acb8bd905a3a3dd02d885cb7b98ab6d99a724b38d1ecf9715ebbb0c9bd1068feb03a7c701d5e36ffd3cc11ec5220c8d0a9709bd0983038101e701a5694d372321150f0b070503011315ba010201c300310101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block20 (.nil))
      22 3054 0x3c160c0e0f06020f0701021f050a020f00091acd011abf020004000601e70118e3acb7b4ad0eeee7baec9b0acf9385bb8112000c01d50103c586acbeab06000601cf01028fea9ad8cd06000601c9017bc7c6a8a305000501c40139d4cbbdbb05001901bf01050395010a01ba01050395010501b50101baf6839d05003d01b0012a0af703001a03b801be010da1024aaa85a69d870af727c5098606e0f4ec99f504faa2bea48902a0a6f9b3a701acfde2b8b15ace88f2ef2997ece2e118db8e8887089eafadad07ebfa9d9307a6ce909102ced3b4b102b7c4dadb01c8e59fb756000503b801a7abdf1eb690b310ff8bf708f3aae904aca6f502b6dd916fa1b167c9db20eff71ecf9713dce126000602880102fec503000502880136d31cb7200af707001a03b8019f01000503b801850200030006028a0118fa8282f5fb0efcb4b4f9fd0ad8eecab2c712000c01f80103c8a4ee90ed06000601f2010291e2f5a3db06000601ec017cb8cccab505000501e7013a89aca2dd05001901e2010506f1010a01dd010506f1010501d80101bca1868b05000606f10190b9a0d30186bc96d17cada5c75bf5f1ef55c99a854f9197f343b4a8eb3ee0acd93a8488ff25003501b0013201001b01b0011a84010d83024aee8688e1f10b8127cf098606e78c9888f304fee6e6fdff02a2aeddadd101ae9c84e8975ba0fcb6c929bdc498e718f1dc8ef108a5f484fb07f390e4c507ada59eb702d185cc9702b9e1dfbd01ca9cfac17cada5c73ee0acd91ed1fba5118ed28108fbbd9f04b0a3f302b8f9b770879768a8bd218e811ecf9713eee701820007028f0181a3020006028f01851ec5200b81060019028f010d8202000513d2010901151a010e0a093e0e07040c0005240101021501320a112124010a0b0007160115070817010e0a044410020816010e0f000a13de010601d8011999e09febb50f8fb9dff3d30ae6bbc4c0a906efe088d7bd18000601c00103cce996eae306000601ba010294bf8dd9d506000601b4017dd6eefa9b05000501af013ad39a96f305006501aa01270b8f03001a03aa01b9010ce5024bcda0dfc29f0b8f27dd09860585939ffbf102a5a082f2bf01aff9cec4d95c9584c8c729f2a4fe891991afe59f08b0baccb507fd96e28b07b6d2b2b902d4b2a0d902bcf0e69301cc9e93cf50000503aa01b094b71ef8f7ab11a4b48f0986f0d104b5ecbd02bc87b97195d969ad9321b88f1ecf97148889260007028001858d020006028001cb1ec51f0b8f06001a03aa01dc0103000019a5020009000602820119a2e8f19fa10f94f290dfc70aeaacf9d6c506f29ccdb78918000601ea0103ce8efdf29706000601e4010295a2cbc4c106000601de017e848b87ef05000501d9013ae8a7a5e705001901d4010503c2010a01cf010503c2010501ca0101bed4f1d105000703c201a5baa9018898888308000503c2018c99bd56d590df4f9197f30b003901aa01300b9303001a03be01a4010cd3024be8bad3dde30b9327e109860586fbb09fed02a689c4bd8301b0b8f5f1b55cb69996eb2a81aeada5199ab5b4e308b3bcbca1088086989f07b9a8b89502d5acddb502bde2e88701cce7d1d350000503c901c6fb9b1f8488bf11aad093098a91cd04b7b88902bcf99571beb569d38721c4931ecf97148fa526000802940199010006029401df1ec51f0b9306001a03c901d201000506e101041502012e020f061202061f130d000b03c9019b020003000602890119a7ad99f9970f97cea995c10aeca5d4a1d306f3baefe6ef18000601f10103cee1f1b5f106000601eb010295d4aab9f706000601e5017e9ad98ed905000501e0013af2ededa105001901db010509cd010a01d6010509cd010501d10101bef78be70500060d9d0192bfd9cf0188b0bfa57cada5c75d9cf39b56e4d6e915003901b5012f0b9503001a03a3019a010d041a0d0d030903240907010c054bf687cdebc50b9527e309860587efb8b1eb02a6bea5a2a501b0d8c9c7e35cc6e3bdfd2a88f384f3199ef89cc508b4fdb4970881bdf3a907bad3bb8302d5e9fbe302be9be98101cd8cb0d55b000501ee01d2aecd1f89d18911adde95098be28b04b89def02bdb28371d2e369e68121ca951ecf971492f326000701ee0186df02000601ee01e91ec51f0b9506001a039801cd010400001b1f0204070c110830180f0701020e14000909d6011987020004000601d80119b0b5ebad830f9d86da81b50af09789b7ef06f5f7b4c6bb18000601c00103d087d8bda506000601ba010296b7e8a4e306000601b4017ec7f59cad05000501af013b87fafc9505006501aa012701001b01aa011986010cc7024c91a1c287890b9927e709860589d7c8d5e702a7a7e6ece901b197f0f4bf5ce7f88ca12a97fcb48f19a7fdec8908b7ffa4830884ada9bd07bda9c0df02d6e4b8bf02bf8deaf501cdd5eed97cada5c73fe995b11f94e29d11b3fa99098f838704b9e9bb02bea3df71fbbf6a8bf521d6991ecf97149a8f7c000701da0187eb02000501da0137fd1ec51f0b9907001a038401c3010400000107008118e902000d000601d80119be82e5bae50fa59ba3a3a30af68199999906f9d29bd5ed18000601c00103d280b388b306000601ba010297cd85858506000601b4017f8bdfb0eb05000501af013ba7ced2c305006501aa01270b9f03001a038a01e8010cbd024cba88b0b0af0b9f27ed0986058cb3e18be102a8c6899ccf01b1f6ebf7c95d99d781d72aaecabaf919b5c6a3af08bcc28be50888d4badb07c1aac9a902d89c93c902c0b8ede301cec48bdf50000501e0018bafc71fa5bbfb11bda49f0993f4c104bc9aed02bfcea972b8c96ac4e321e89f1ecf9714a4f926000701e00189bd02000601e0019b1ec51f0b9f06001a038a01b40104000018c3020009000601e20119d09488a2bd0fb08c84fb8b0afde483c5d106fecba5958518000601ca0103d4cc81979b06000601c40102999480dadd06000601be017fe697cc9305000501b9013bd1e8f0ab05001901b4010503d0010a01af010503d0014201aa01290ba703001a049001c2010ca3024cf0bc98e7b70ba727f5098605908481d3d902aa998cb1d701b2f5bad1815ddc809e9f2accdd99b119c7d1c2b708c2c5ebbd088eb3a78307c6d6d4e102da918d8102c29cf1cb01cfd787e7500005049f01b8fd8f1fbbdea311c9dca7099ab6b904bfb28502c1b1e1738a816b90cb2280a71ecf9714b3b126000702e6018bd502000602e601c31ec51f0ba706001a049f01a1010400001a2101041418130103191808050601010301120000000f0703110205301401021427020b01012b00081801030101182a0654160509180e080406111011000a06d9010602b80119d99cd9d6a90fb5c4b5e6ff0b81d5b8dbed078187e9f4d10591ec91f7d503d5f1e89ecf2400060294010299f7bec5c9060006028e01018093b3d9e70600050288013be6f5ff9f05001902830106e6bd86f105000a01fe0102a294acfb05000501f90101c1efabd901ae8c9afd0194e0b1f1018abd9f9b7cada5c75ed4cea5588fd9d74f9197f345b5c1f940cfe3f33a8488ff31cae5fb2e94b58929b9e1ed1fc6efb71de089fd1daff39d1bd9869f4c003101b901380bab03001a039001af0109040202020e0f190403020101030d1007010302020216054d8bd68d82fb0bab27f9098602ab82cdfc9b01b3b4e1fddd5dfd94ecc32adbe6c8cd19d0d791fb08c5c7dba90891a2dd9707c9acdabd02db8bc9dd02c38ef3bf01d0a0c5eb5f000501d701cfe3f31fc6efb711cff8ab099dd7b504c0fdd102c2a3bd73b2dd6bb6bf228cab1ecf9714bacd26000701d7018ce102000601d701d71ec51e0bab06001a02fb01970103000018a7020009000601d90119dde182b09f0fb8a0ce9cf90b83ce93a6fb0782a68ca4b70592e09a89d303d6c4dbe2a924000601b501029aa99dbaff06000601af010180aa81e0d106000501a9013bf1bcc6d905006501a4012701001b01a40118a6010c97024d99a38790dd0bad27fb098602abb7aee1bd01b3d4b5d48b5e8ddf93d52ae3aba09b19d599f9dd08c788d39f0892dab8a107cad7ddab02dbc8e88b02c3c7f4b901d0c5a4ed7cada5c740db97a51fccb88111d386ad099fa7f304c1e3b702c2dcab73c78b6bc9b92292ad1ecf9714be9b0c9bd1068feb038da701d5e36ffd38e11ec51e0bad0a9709bd0983038101e701a5694d372321150f0b07050301130c93010401a800250101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,2,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0x118d0200050601fb0100050601f10100052101db020303190b06070c040107110718260a01100510d91600052101c90100052101c102291f15020111071818170c0603010301100510bf1600053101bb0100050601b90100050601b30100050601b10100053e01a502020f01071603101d0a11180311050e0510a31400051f01970211020103011701110403150311070c1b091107011405109502030000108f0201000010892600050601f50100050601f10100050601e10100050601df020100000fc702010900430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block22 (.nil))
      35 376 0x139502010000138b020a021b0c0c0f6516051918030d04040110051389020300001387021709100f3405092a01080c010c0513853400051d01d7021801041301130b121104022c051402010101120512d51800051901cf02030f1c1d180e1c1d012e4a2906020e0512cd1400051b01cb020c070120102606020131110302010101100512c91600051901b7021a0302031a110b1215042e0313060e0512b50203000012a10203281d0703720204161a040903092900051c01129d02010000128b02031b0415031006171b25020108011700061601fd020d0b0c3813151f010c01010201080e1100051201f3020d06023c30180406030c0a0502000011e91300055f01df021309101c170113280d1008010c0511dd021c1b05090f181106151c0005300102010601120511db0205000011c1020d051a100c2a0229050206060c010e0511bf020101030316030711441b010c01020901100504000011b73900050601b10100050601ad02010000119b02010900450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_11Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block23 (.nil))
      36 319 0x15d1022703050f0a3016021205190212030101100515cf1700051701bf021d0104430713031402280c010c0515bd0203000015b318000506019f020100001587021b09090f2e021007011818020d030304100515851c00051901fd020c0b022f150b100f0702191206010e0514fb1400053d01e502100301062e2d1a23040902020c0514e302130c282417011101072504080c0514e10205000014d90209231704154c02050a080a0514d73800051f01b3021206040909061806120c0933020a060301010101140514b11a00052501a901000506019902010000149502192e040112060f080104100319190e0514930203000014892000051e01fb021a090104121505290402161b0c01020a101300051c01f50100051c01e70205181104051811250c060d0803010e0502000013cf0201000013a102011f00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block24 (.nil))
      36 338 0x19bf02120612040101390c03161d07040301040201120519bb02220220271206100918020b0802020e05040000192e000501b40119a102070b120902311514041b020c050302011005199d02030000198d0208102812100103031918021004010101100519893200051901ef0214150201180924032407050a0e010e0518ed0203000018c71a00053301b502220206120a0e2f011816070108040601100518b1020e040402180b2119020a0f17030b0507100504000018ad020100001891021606111a051817010e090118020b01040502124800054701dd0100050601b30100050601ab02010000179b022604040218090e01042902011502012f010112051799020300001793021b1a160311040317011a0b0104040201100502000017833c00050601eb0100050601bf02010000169502161a0428190101010e0522140c0516910203000015f902012000450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block21 (.nil))
      18 2532 0x1405011804051201182f0d0c0212040110000611ef010225070202791330010303060605010103011213000b1bc9011ff7020004000601d8011792e5e78bf906000601d20109f5e2bebbfd06000c01cc0103a7a0ea93ff06000701c601fdfa8cbf9905000601c00173b7bfee9705000501bb0135ef9de6cf05006501b601270a9b03001a03de01f60110850245b8b1b5a3eb0a9b26e909860df1d6d7baaf06a884bf83a104d0c7c7e8e5028dac95818b01a1cdd9b3ed54d3aeeab326bd95a4dd178b8ce2eb07d984a0f907a9f7bfc706e9938ccd02b8d2bfed02a386aeef01bbcb8cdb55a291b53a9aefe31cb685e70ff0879b08a8b4c50487dca102a2a5cd67f8ed60e1ef1edb9b1ecf9712b6dd08b09305d9d902e5b101c781689f33871cb7210a9b019c001a03de01fb01000518b4010602ad0117adffdba7bd06000602a7010a81b6ddfed106000c02a10103ab929faa9b060006029b010280a4c5ffdd06000602950174bf94979305000502900136aec593ab050019028b010503de010a0286010503de010502810101b09decad05000703de019ca0a57df0dfd707000503de0186abe9508dc8c307000507a7018d97cd3adfa48f07000507a70189b5b729faf59d29b9e1ed1cd7b9a31b85d3a11ad9edc11ab0b2d11996c6ab18efbadb119aef9527003101b6013b01001b01b6011f85010fc3024689ff91f6b70aa726f509860e81ffe9fe8b06afba8da28504d5fff8d4d9028fe8d9e0d701a38bcfba8155b6ecd59f26eab1b2b117a69dd1b707e289f0bd07b2c5e28306f1959de102bbc1f68102a5dcb4cb01bda7c6e75686abe93adfa48f1cd7b9a31082dba708b297b9048cbf8502a4fae168f38161d3cb1effa71ecf9712ccb10188000701f401e8d502000601f401c31cb7210aa706001a03aa01c2010300000006000601f90117b2c48481b306000601f3010a83afb8c9df06000c01ed0103abe592edf506000601e7010280d6a4f59306000601e10174d5e29dfd05000501dc0136b98bdae505001901d7010503c9010a01d2010503c9010501cd0101b0c086c305000603c90187b6bfcb7e8996f97cada5c70c003d01b6012e0aa903001a03dd01f3010fbb024697cc8c84990aa926f709860e84dc82b48506b0d8afd1eb04d6f480e6d702909dbac5f901a3aba390af55c7b6fcb126f1f689ff17aae0b99907e3cae8b307b3fdbd8d06f2c0a0cf02bbff94af02a695b5c501bdcca5e9569785c73aead7c11cdd81ed1085e9a908b3e7f7048da4eb02a5b3cf6987af61e6c51f85a91ecf9712cfff0187000702a701e99b02000602a701cd1cb7210aa906001a03ee01b90103000003150119010239250202100411001003ee011ebf0200040006029e0117c090fe8f950600060298010a8999c8ab8906000c02920103adddedb983060006028c010281ebc1d5b50600060286017599ccb2bb05000502810136d8dfb19305001901fc01050ac5010a01f701050ac5010501f20101b1a6d5850500060ac50188859dbd7ed2bcdf7cada5c756c992e150cbe0eb4f9197f33fbe96a53b8cf1d73a8488ff2dacb4bf28003501c7013301001b01c7011ebe01020404030a060f0f02380a0e190907010403120546c0b2faadbf0aaf26fd09860e8cf0cbd5f306b4b396e19d04d9d0999cd10291bbdcf5df01a48a9e93b955f995f1e72788c490e917b8a8f0bf07e88dd09507b8a4ceab06f6c1a99902bdb6efb902a7c0b8b301bebac2ef56c992e13b8cf1d71ceddbcb108f93af08b8d9b1048fd69d02a6de9969c4b9629fb31f97af1ecf9712dae90199000701ef01eaed02000501ef0133eb1cb7210aaf07001901ef010f9f01040000020e180802131d180802030902010e15000e06da010601d801188d9ab287eb06000601d2010aaa9dcca7f706000c01cc0103b8df99b7fd06000601c6010288b98fa1cb06000601c0017899fba6c505000501bb01388c8eefed05006501b601270ad103001a03b701b3010e9f0248a7cf9697c10ad1279f09860ebb8feaeb8d06c9b5df8de304e985a3ceaf0298bccaafa101a8a4accfc75893858b992888d3e297188598d4c10881ddc6eb07d0d7dad5078d9cd9e702c5c7f3c702af89c8cd01c3ab92915c0005028101cedba91dccadb510c481d108d4b1cf049d98e302aea4e76c9ec764e1cd1ffdd11ecf97139897260007028101f49301d5e3689f35951cb7210ad10e001a03b701990103000007032c0301027b131602160202120401100000000f0a161001210c070301091612150202102a000a09f2010601d801189ae7ac95cd06000601d2010ab087dc89a106000c01cc0103bad7f4838b06000601c6010289ceac81ed06000601c00178dde5bb8305000501bb0138abe2c69b05006501b6012701001b01b6011c89010e890248d0b684c0e70ad727a509860ec3a4b48cfb06cd90c69d9504ebe1bc84a90299daecdf8701a983a7d2d158c4e480cf289fa1e9811892e18be70886a0aecd07d4feebf307919de2b102c6ffced102b0b4cbbb01c499af977cada5c73cf0f5bf1ddd879310cdabd708d9a389049fca9502afcfb16cdbd1659abb208fd71ecf9713a3810188000702a701f5e502000602a701b31cb7210ad706001902a7010e84010300001a331905050b1a19021104020c13000509010107008104000506ca010602920118a8b4a6a3af0ecbb8fdaee90ab5f1ebeacb12000c02800103bcd0cece9906000601fa01028ae3c8e28f06000601f40179a1cfcfc105000501ef0138cbb69cc905001901ea010503c0010a01e50102a294acfb05000501e00101b7b9aeff01ae8c9afd018ce0eda7018384b3ed7cada5c759c9a2d353b1acd14f9197f341d7eedf3d938fd53a8488ff2ef5cf8d2bd6e6cf38003501b001340add03001a038b01e1010df10248f99cf2ea8d0add27ab098606d0ebadacc704eebdd4baa3029af98f8eed01a9e2a2d5db58f6c2f68528b5efefeb18a0a9c38d088ae396af07d9a5fd9107959eeafb02c8b7a9db02b1dfcea901c587cc9d56000501db01938fd51dede0f110d6d5dd08de94c304a1fbc702b0f9fb6d98db65d3a920a1dd1ecf9713adeb26000701db01f7b702000601db01d11cb7200add06001a038b01f0010300001bad020009000601dd0118bac5c98b870ed6a9df86d10abdd4d6978312000c01cb0103bf9c9cdd8106000601c501028caac4b7e706000601bf0179fc87eae905000501ba0138f5d0bab105001901b50106e6bd86f105004c01b0012801001b01b0011bac010dd90249afd0dba1950ae527b3098606d5e4b6ebdf04f28df5829b029ccc92a3f501aae0f1af9359b8ec92cd28d482cea318b2b4e2950890e6f68707df84e9b9079acaf6b302caaca39302b3c3d29101c69ac8a57cada5c73dc0dd9d1e84839910e38de508e4d6bb04a592df02b2ddb36dea93669f9120b9e51ecf9713bca30c9bd1068feb02f9cf01d5e36ffd35f91cb7200ae50a9709bd0983038101e701a5694d372321150f0b07050301130dd6010401b4001f0101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1303,1,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 219 0x118d0200050601fd0100050601f10100051f01db0218181818040d010432020d0108010e0510d91400052101c90100052101c1020602011c0b0408011847010b01090301100510bf1600052501bb0100050601b90100051f01b502080823290f092f010408050403010e0510b31400052101b10100053a01a5020d120904180c055f140c181b04050a03100510a31600051901970213040c0805480f200408090301010e05109502030000108f0201000010892000050601f50100050601f30100050601e10100050601df020100000fc702010900430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1303,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block27 (.nil))
      35 405 0x139502010000138d0266080802280c144305090e020c05138902030000138902021d0f1d170511190209070601020e0513853200051901d7021107280305480b0a0a05050402020e0512d51400051901cf0205071621110b0c2c050c090101020e0512cd1400051701cb02041f140c0905610b0d2c1b030c0512c91200051701b7022d01060c21013203070707010c0512b50203000012a1021a0102246412122e060107092500051a01129d02010000128b020507072406024648160218190c1600051a01fd0208040f190b191c0601013002070106010701121500051601f302060b0407140f1d1a0218210a02040e0502000011e91700055d01df026b191d071817011817050f0401010e0511dd027106011818180a050702041418090d010101120511db0205000011c102080f041607202319100a0f080c0511bf0219180111140715022b0a030607090e0504000011b75800050601b10201000011af020b25071d1f0101010101143004010e0511ad02030000119d020d0c0d1814621207161b100107010e05119b02033500450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1303,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block28 (.nil))
      36 364 0x15d30201831d030d101502191d060b0101010e0515cf1600051b01bf02040f051305181818040e1a0402061001100515bd1600051f01b30201000015a1020904191823040917010d1d0303010e05159f020300001589021e161106110c170104141804010b0702100515853500051901fd02040407145b043c01501c080e02010e0514fb1400054b01e50205070c0803011818481f11042e100601100514e302381804140a020903300206010b0101010101120514e10205000014db02031701180b0507190d10010e04010e0514d74600051701b5020c36260e0812081b010e06010c0514b11200052301a9010005060199020100001495020d231c220701250d100203040c05149302030000148b1e00054d01fb020a07072b051810270c05090e01010e1100053101f7020c1a1810080b0a16040514040e070e0513f50203000013e7020a02160e0c0c2f01121c040707010701100502000013cf0201000013a302013a00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1303,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block29 (.nil))
      36 349 0x19c1020e08020215030f2315072c0909070e0519bb0215060112051918181701180207010b042600057e011901000501aa0119a102160242551512022c1c0305110c05199d02030000198d020c0205061719173d0f0e08010c0519892a00051701ef021304030f1418253c060401020c0518ed0203000018c91800053301b702150103110403020f0106582040020403100518b1021103021a0f09042504032e04070b0203100504000018ad020100001891020c090202220b03060f0318171b070904024600074501dd0100050601b30100050601ab02010000179b021a150904142d0317190206020a050e051799020300001793020505011e122c010318130502070106020601120502000017833a00050601ed0201000016c102420630180e080101111f100101030202100516bf020300001695020a080416040e3306011c1409090202010101120516910203000015fb02014100450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block26 (.cons rankEight1155Head1213component_11Block25 (.nil)))
      22 1265 0x208102000a9b26e9098601eb81ff828f9d4eabaaabafdf4acbefb7fbe145b8b1b5a3eb18eecfe7fecb1792e5e78bf90ef5c9beb2ad06e3febfa2c304d0c7c7e8e502a1aa958bc101a1cdd9b3ed54d3aeeab329aacc93f7178b8ce2eb08a28f9dcb07d984a0f902b8d2bfed6b000601d401bbcb8cdb55a291b53a9aefe31cb685e70ff0879b08a8b4c50487dca102a2a5cd67f8ed60e1ef1edb9b1ecf9712b6dd08b09305d9d902e5b101c781689f33871cb7260a9b44001901d4012080010200001f8f02000aa726f5098601ed9697d7f6f14f87b2c7fcfb4ba3c498ecc54689ff91f6b7198bec88a49717adffdba7bd0f878dd1e2c106ebfac889ef04d5fff8d4d902a3fe9883a501a38bcfba8155b6ecd59f29db95dbf317a69dd1b708abeadf9707e289f0bd02bbc1f68171000701d401a7c6e77df0dfd73f8d97cd1cd7b9a3119aef9513000501d4018cbf8502b6f0b368f38167d0911effa71ecf9712ccb116000701d401e8d502000601d401c31cb7260aa706001901d4011f8e010200001efd02000aa926f7098601edc49be69dbf4f96deccdf954bb292a8ffab4697cc8c84991990dbb8aab917b2c48481b30f8a83d4ffef06eda4c9c5e104d6f480e6d702a4b6edeccb01a3aba390af55c7b6fcb129e3a1fd9d17aae0b99908adb9ffb907e3cae8b302bbff94af71000601d101bdcca5e97e8996f93f99b7a31cdd81ed119e9adb14000501d1018da4eb03000501d10187af67d0911f85a91ecf9712cfff0e000701d101e99b02000601d101cd1cb7260aa906001a01d101fc01020000000aaf26fd098601eecea89191a94fc4e2db85e34bddfcd9b7dd46c0b2faadbf199fa9c8bd9f17c090fe8f950f92e5ded7f906f1a2cdf9b704d9d0999cd102a5e0efa8bd01a48a9e93b955f995f1e729fbc6e19b17b8a8f0bf08b2a7e09f07e88dd09502bdb6efb96d000601d101bebac2ef7ed2bcdf3fbe96a51ceddbcb11a89dad14000501d2018fd69d02b6f0b369c4b967d0911f97af1ecf9712dae916000701d201eaed02000501d20133eb1cb7260aaf07001901d2011ec702000601d201d1279f098601f4dcee84a1d751c9cfac8b9d4dd6acebf7a348a7cf9697c119f28ef9a7e1188d9ab287eb0fc4bc95cb8730000701d201e985a3ceaf02ada4a2a6c301a8a4accfc75893858b992b859797e5188598d4c108cdeb84e10881ddc6eb02c5c7f3c72f000601d201c3ab92910181f1e8a1418eb0db1dccadb511e181d315000501d2019d98e303000501d2019ec767d0911ffdd11ecf971398970e000701d201f49301d5e3689f35951cb7260ad10e001a01d201bb01010000000ad727a5098601f5e6faaf95c151f7d3bab1eb4e82979cafd548d0b684c0e71a80dd89bac7189ae7ac95cd0fcd9e9fa39109f1f189a5e104ebe1bc84a902aecea3e2b501a983a7d2d158c4e480cf2b9dbbfbe31892e18be708d2d8e5c70886a0aecd02c6ffced102b7d8839101c499af970182bb8e8741b38fdd1ddd879311eb84a508f3f1bb049fca9502b6f0b36cdbd167d091208fd71ecf9713a3810c9bd1068feb02f5e501d5e36ffd35b31cb7260ad70a9709bd0983038101e701a5694d372321150f0b07050301131c91010100001be9020f0a181503100106011701181807100210051be7020a0802020617012f230506031802150210051be5020500001bb3020100001ac502120503130726120907110601180d0504010212051abf020300001a8b020102ae00290101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_11Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,1,true⟩],1875,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1698 0x10b702000ed52ba109860986d384e8dd06d1d6bfa29103829bd6f89f01e7ddb494f979b0f6e0a737969edaa9218dac82ff0b84b9abd50ac0f4d2eb09e5f8bbc303c0a6f0f903a1fdbec101c090d4fd71ffa8a93bdb88f757000501d001a4bccf03000e01d00185f960a9812c8dd51ec99512f3c90e000a01d001dbfb02000801d001d501001a01d001b601020000150d08191c14021b09120d090c0000000501120b3f1c1a0311030a20000b01d801d72ba309860987f1888caf06d2cab0cdab0382d0adaee501e7fd81cfa379c1bde6bd379de1f4b32191edf9850b85f9fdd70ac2ac89e909e7a3beb103c0e483a303a2b6bfbb01c0aaef8f728eeeb33be39bad52000501d801a6d8f503000e01d8019aa360a9812c93d71ec99512f6930e000a01d801dc9902000801d801d701001a01d801b3010100000f04012a091917011206181404010e0000001303191106022b02021801141009020227000b0af9010ee12bad0986098e8798bec906d78de7a5ad0384d7ddbfc301e99b84f2f57a94a185ab37c3b1f6e521a8b7c7a30b8dbd97e10ac9c19cdf09edfaccd703c395def503a4d3c49d01c1adf1e972dccce54f000901ac01b1e6b303000d01ac0195fff560a9812cb1e11ec9951383850f000a01ac01ddaf02000801ac01e101001a01ac01a701010000000eed2bb909860995bbac94b506dcc58fa8c9038793e486e701ead8d5d0f17af7cbaaaf37f0c593a121c3c38bc70b96c183ed0ad28de6d309f5fcddeb03c684ccf103a7a9c9f901c2cb8ed573b9f1a155000901af01bf909708a3c38b07000901af0196f9f160a9812cd5ed1ec9951392c10f000a06cf01dee302000801af01ed01001a01af019901010000109302000ef32bbf0986099995b5ffab06dfa0e3aa970388b1e7aab901ebb7bdffef7ba9a0bcf138878ee1bf21d188edd90b9b82f9f30ad6b48bcd09f9fde6b503c7bc83ef03a8d4cce701c399dd8b73e8c3bf58000901ac01c5e58908a4808907000a01ac01b6ef60a9812ce7f31ec995139a9f0c9cab11000701ac01dfbd02000801ac01f301001a01ac019201020000000ef92bc50986099cefbfeaa106e1fcb7abe50389cfeace8b01ec96a6aeed7bdaf5cfb3389dd8afdd21dececfeb0b9fc4eff90adadab0c709fdfeeeff03c8f3baed03a9ffcfd501c3e8abc1749795dd55000901ad01ccb9fb08a7aafb07000901ad0197f3ed60a9812cf9f91ec99513a1fd0ca1a112000701ad01e09702000601ad01200ef903001901ad01108b010104000703f401f702000f8b2bd7098606ea8fb3b0cf038da9f4b98101eeb2dfbbe77ceff586f938e1b59ab722879ff6a10bad8ad28b0ae7cd9fb50a8a8288dd03cd99dfe703ae80d89f01c5d496e375a38cb74c000901a901e0b8d108b1abd107000a01a901aae760a9812db08b1ec99513b9970cb08311000801a901a501000801a9018b01001a01a901f601000501a901f502000f8d2bd9098606eb83a4dbe9038ddecaefc701eed2acf6917d80bc8d8f38e8f8b4c1228be1eca70baecba48d0ae984d6b30a8bad8bcb03cdd6f29103aeb9d99901c5eeb0f575b2d2c14c0009019e01e2d4f708b2b9f7070009019e0199bf9160a9812db68d1ec99513bbe10cb1d5120007019e01e2c3020006019e011f0f8d03001a019e01f4010200000fe302000f9d2be90986039183fea3f701f0cf98c8e17e84f4bebf39a592859122aff19cd70bbad0b49d0af4c08ea334000701a20181e0e901c7c0828576af83910c000901a201f4b7a708bbaca707000a01a201e1e160a9812de69d1ec99513d0b10e001401a2019d01001a01a201e201020000010700810fe102000f9f2beb09860391b8d4dabd01f0eee6838b7e95bbc4d539acd59f9b22b4b392dd0bbc91869f0af5f7c5a138000601bf01b2bae1e301c7da9c9776bec99b0d000801c40110f6d3cd08bcbacd08000901c4019af68b60a9812dec9f1ec99513d2fb0f001201c4011d0f9f03001a01c401e0010200001e03030f09291804032a05010309030404021200000007181805125e09220818040101060c0110002d000a01c901b52c8109867fcbc988c739ffb8be8922e688a59f0bccd88cb50b85d9a28b06e592848303d79de0d902a1dbac8101c9fabbdd5e9fc6c539f8d5cd1aab9ba3118f8aef08c8d7ef03e1cd8502a0fb83019cd5d960a9812eaeb51ec99513efa90c9bd1068ed102e3df01d5b96fe732e91ebf1c0fb50a9509bd0983038101e701a5694d372321150f0b07050301130fc9010100006f020214020718050d06130203300505080303011400000013010205050c07181001190102021918060a07021401bf00090d010fc3020104002b0101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,1,true⟩],1761,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block32 (.nil))
      26 1963 0x19154306012908040903040202020e00000063030d05080f19181818230b02010e21000a0bd4010df12abd098612ed9cd595f708c8f5e0f2d906a4b49cb1fd02edd1f5d0f301dbb193b0c572f596abdb349dfec2b51fabcbf4d30ab999a6f109f9a195cf09a391acc703a8b5dcc5038bdb8eed01b5f2b9f973e08dcd55000901b501c4cb8b03000e01b5018dc560a98129e0f108001a01b501f101001a01b501c301000502e701bb02000df72ac3098612f5afd19ae108cccfeaddcf06a78ff0b3cb02eeeff8f4c501dc8ffbdfc373a6ebbe9d34b4c890d31fb991d6e50abddb9cf709fdc7bac909a792b59103a9ed93c3038d8691db01b6c188af749290fb58000901b201cbdded03000e01b201cac360a98129f2f708001a01b201f701001a01b201ba01000504b4010dfb2ac7098612fae6f99dfd08cf8bf1a4f306a8f7d389ff02efd9a5e1d101dccf96d49773c7f9cac934c3cec4e71fc295c2f10ac0dcc0fb0a80b6a8c509a9e8baed03aae7b897038df893cf01b6f5bcd374b3bdef55000901b501d0bfd903000d01b5018df39760a98129fefb09001a01b501fb01001a01b501b30101000011b102000dfd2ac9098612fdc2cd9fcb08d0a9f4c8c506a9ebc4b59902f08dfc989701dceee48ec173d8c0d0df34cb91def11fc6d7b8f70ac29d92fd0a81eddfc309ab93bddb03aba4cac1038eb194c901b78fd6e574c494a95e000901cd01d2f0cf03000d01cd018e87c160a9812a84fd09001901cd010dfd02001a01cd01b001020000710403140813012b05180c0c060d05011016000705ec01119f02000e892ad50986138de8c5a99f08d7de889eb106afa2ecb8b502f2ca82dfbb01deacb4ecbd74bbeaf5e334f8a4fbad1fe1e2fd9b0acba0ff890a8abaa9b709b395ceef03ae93b8bd0391879aa501b8acf3d175a89b8559000901b201e1969303000e01b20181bd60a9812aa98908001a01b2018901001a01b2019e01000602e401932adf0986139bb2e9b1a508ddf498d0cb06b3e6a390b702f4d1b2f09901dfcab8908f758ece94d1359df4fddf1ff8accbb90ad2e499930a91cfbcad09b9ecdd9503b0c5948f0393a49f8701b9aff6ab75fbcba739f8d557000604b901ed8ae103000d01b5018fe78f60a9812ac7931ec99512abf30f000607a0010501b2010904b9019301001901b201118f02000504b901ff02000e9f2aeb098613abd8e1baf908e5a8aca6b706b99dcb93d302f78db9b7bd01e18888ee8b75f1f8b9d535cb889a9b2093b88fdd0adbe8859f0a9a9c86a109c1eeeea903b3b4828b0395faa4e301bacd93976edbc49b39ff97c55c000501af01e8c0cd03000d01af0190e18b55c1b72aeb9f12adfb0c9bd1068fa902e3df01d5d118000801af019f01001a01af01fe01000604bc01a72af3098613b6c7b1c1b108eaa0b9b4ff06bced90c0bb02f8e09391d501e286bed7b376b494d2ad35e99582c320a5bfe7f50ae1eacda70a9ff9e29909c79af9e103b5a8cbb30397dea8cb01bbb5fbdf6f99dcc33a9fe19d1aab9ba30ff1b1e560000d01d50191b2b355c1b72b83a712b8a30c9bd10692e102e3df01d6c918000805f201a701001a01d801f3010100000306040a230c7214060c35080c0000001307042b3101231f030201010c22000a06ff010eb72b83098613cca4d1cea108f490d3d28f06c48c9b9a8b02fc85c6c68501e483aaaa8377b8cd83dd36a5aed39320c9cf98a50aedefddb70aabb59a8909d1f390d103b991de83039ba6b09b01bd87ccef70968d933ae0f4cd59000501b50183949503000d01b50192d58360a9812bb3b71ec99512ccf30c9bd1069914000502e701d8b902000801b501b701001a01b501dd0101000010cb02000ec52b91098613dfa69dd9c308fce2eacbcd06cab7b4c8c102fef6a3c3ef01e5e0c8c2a978acbeaef736da8589d920e99cd2cf0af8b49bc50ab5b99afb09dba0a4d303bcbddea9039eb5b6f101bebf83ed7182f7d93b99f5c762000501b20192da9f03000d01b20193e3a960a9812bddc51ec99512def90c9bd1069fd315000501b2018b01000801b201c501001a01b201ca01000602e501cb2b97098613e7b999dead0980bcf4b6c306cd9388ca8f038094a6e7c101e6bfb0f1a778de93c1b936f0ced7f720f6e2b4e10afcf691cb0ab9dfbff509dfa1ad9d03bdf595a7039fe0b9df01bf8dd2a371b1c9f73bb2ace958000501b30199af9103000e01b301a0a760a9812befcb1ec99512e6d70e000a01b301dae502000601b301210ecb03001a01b301c3010100000107008110bf02000ecf2b9b09860982f8fafde706cefaeba0c30380fdd3d4cd01e6fecbe5fb78ffa1cde536ffd58c8b20ffe6a0ed0afff7b5cf0abcceadf109e1f7b2f903beefb9fb03a0d2bbd301bfc286c771d0d68b3bc2d1d560000501ac019de7dd03000e01ac01c8fb60a9812bfbcf1ec99512ebeb0e000b01ac01a101000801ac01cf01001a01ac01be01020000000ed12b9d0986098496fea1b906cfeedccbdd0381b2aa8b9301e79e99a0a5798fe8d3fb378798a6952184a896f30b81b887d10abe85e4ef09e3a2b5e703bfaccca503a18bbccd01bfdca0d971e09c953bcae48b1aab9ba310a0848308a3c38b03e1cd8502a0fb830194dda560a9812c81d11ec99512eeb50c9bd1068ed102e3df01dbbf6fe732e91ebf200ed10a9509bd0983038101e701a5694d372321150f0b070503011310bb010101af00310101000100
      (by decide) ⟨880, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block33 (.nil))
      25 1811 0x190118050c071701120302190417150f000503ac0101040312011d1206110601290713010510000c0cb6019d29e909861df7f595899d11fb938cd2ab089588d799e505feb1849bb902dcadc7ddf701d181de9ee16dbdeea8bf31e1f7fb911dedfb96d709f9feb29d09bd8990a308eb82b4bb0394addae102f980e6e901e29a8abf6ea3dec95a000501b501a8a68903001201b501b7e155c1b727e49d17efab0b000701b501b4bd02000b01b5019d01001a01b501d9010006099f01a129ed09861e80fc82b9a11280cab4d5c70897c4dde189068098e6f1ed02dd96f4cb8301d1c0f993b56ddefcb4eb31f0feafa51df6ff82e309fcffd6a109bff7fe9f08edd8ba970395a7ffb502f9f2e8dd01e2debeeb6ec58bbd39f8d5cd20b288fd0fe6dd9566000e01e701e0b555c1b727f0a117f6c70b000701e701b5c102000b01e701a101001a01e701d10101000005010603211602170205181803060a06100000001901030118080e02181206121e140401102a000f039601a329ef09861e85bfb991a31283a688d7950898e2e184db06818cd89d8702ddcbcb81c901d1e0c6cddf6defc3bb8131f8c1c9af1dfbc0f8e909fec0a8a309c1afb59d08ef83bd850395e591df02faabe9d701e380d9816ed5e1f739fc94e920b6fab70fe7d79166000d01b30186f4df55c1b727f6a317fa950c000601b30103b68303000b039601a301001a01b301cd010005039601bb02000dad29f909861e9c90cac9ad1290f0acdf9b089ef8f1b6f50685d08ef58902dfd2fb92a701d2fec9f1b16ec2a6d9ef329e91cbe11e928ac7870a8683c2ad09c8c4c89306e5928483039896edb101e4abdbef6fa992993aa7eb8720cfb1d90ff3cbdf65000d01e30187dab155c1b72894ad188c9b0c001201e301200dad03001a01e301ba010200000d0748110514061701030c0303040e0000000f10021b152a0702280d0d0204010e260007068801010700810000000db92a8509861eb7a592d9b912a196a4e8ef08a6ad858ce1068b87b6f8a502e28f81d9cb01d4bc9acfad6fa5d0fef332cba4e89d1ead968bab0a8f87aeb909d191928708fddcdcbf039b85dbad02ff9ef49501b094de81708d98f53adc9fab66000501b80181f1a303000e01b801d4ad55c1b728b8b918a1ef0b001401b801b901001a01b801a30101000012a102000dbb2a8709861ebbe8c9b1bb12a3f1f8eabd08a7cb88b0b3068bfba8a3bf02e2c3d8909101d4dbe889d76fb698858932d2e882a71eb1d881b10a90c880bb09d2c8c98508ff87dfad039bc2edd702ffd7f58f01b0aef893709defaf3ae4fdb168000501b50184a29903000d01b50188e8d755c1b728bebb18a5bd0c001401b501bb01001a01b501a001020000000dc52a9109861ed2b9dae9c512b1bc9cf2c308ade198e2cd0690bedefbc102e4cb88a0ef01d5f9ebada97088fba3f732f8b884d91ec8a1cfcf0a988b9ac509d9dddbfb0985deedd3039df4c9a90381f4f9f101b1b1faed70f19fd13b90d3cf65000501b5019096e703000d01b50189cea955c1b728dcc518b7c30c001201b801210dc503001901b801128d020006039a01cd2a9909861ee4c7b5c9cd12bcaaecf8fb08b2d9a5f19506948ea4a8a902e69de1fb8701d6f8a196d170cb97bccf3396c4ed811edaa9a7e70a9e8de2cd09dfbbb7f3098b8af98b039fe992d10383d8fdd901b29ae3b571b3f9b93bb3cbe75e000501e20199dabf03000e01e2019fd160a98128f4cd08001a01e201cd01001a01e201ff010100000824031f13141d13070210050c0000006a0706010315181811040317010f09191026000b039a01d32a9f09861ef291d9d1d312c4bde8fde508b6b3afdc8b0696e9f8a9f702e7bbe59ed901d7d789c5cf70fceccf9133ad8ebb9f1ee7ef89f90aa2cfd8d309e3e1dced098f8c81d503a1a0c9cf03858480c701b2e9b1eb71e5fce73bcde5f95e000501b801a0eda103000d01b8018adccf60a9812986d309001a01b801d301001a01b801f5010005039a010dd92aa509861effdbfdd9d912ccd0e582cf08ba8db9c7810699c5ccabc502e8d9e8c2ab01d8b5f1f4cd71aec1e1d333c3d889bd1ef5b4ec8b0aa791ced909e88881e709938d8a9f03a2d880cd0386af83b501b3b880a1729880955b000901e201a8808303000e01e20199cd60a9812998d908001a01e201d901001a01e201eb010100001f031a130518100302010212030326040601120000002f420a181209060a03030a26000a01bf010ddf2aab09861f8da6a1e1df12d4e3e187b908bde7c3b1f7069ca1a0ad9302e9f7ebe5fd01d994daa3cb71e096f49533daa1d7db1f82face9d0aabd3c4df09ecaea6e109978e92e903a48fb7cb0387da86a301b486ced772ca83c339f8d5cd1aab9ba310af92e508a3c38b03e1cd8502a0fb83018bd6cb60a98129aadf1ec99512abf30c9bd1068ed102e3df01d5b96fe732e91ebf220ddf0a9509bd0983038101e701a5694d372321150f0b070503011311e1010101b500290101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block34 (.nil))
      31 2401 0xcab28f709861bf5f1e7f0ab10e0aad7f6cd0bfbd5acc2b707ced99caaa305cae3c7fcef02c4f389b8e101c2f89fa287668e9cc8d92eb581acd71beccdce8109a499efab08ebb1d2954a000601b901f990c68704000601b90196d8f09b4bb6c19b22a4b4f514c986930a85f6b514000501b901dedabd7db1876fa881258dab1ec99516a1cd12000701b901afe102000601b901d71ebf220cab06001a01b901e90100060ee401af28fb09861bfef8d5a0af10e5e1fff9e90bffc5fffbcb07d195a2f1c705cccbaad3a302c5dcb6a5ed01c3b7ba96db66afaad5852ec487e0eb1bf5d1ba8d09a79b93af08eea0c09148000601d301fa8aeadb04000601d3019789dedf04000901d301cfdbf70a8997b107000501d301dfcc997dd9db6fcc8d2599af1ec99516a8e912000701d301b001000607b9013deb1ebf220caf07001a01d301dd0101000021011a150215040f0405041202240c011016000a10a0010cbd298909861c9ed0d488bd10f8e3cc858b0c8d90a483d107d9e7b9eb8505d2f6c481d902c8cd93a3d701c594d8af8167a39c809f2ef8de97b11c959ef4b709b1dfd1bd08f8a4c18349000601bc01fdb6eb8104000701bc01b4e1cd03000901bc01e788950a94cae307000501bc01e2da9b7ee88170cab725c3bd1ec99516c28b12000701bc01b4d702000601bc01b11ebf220cbd06001a01bc01b701000502f701ad02000cc1298d09861ca7d7c1b8c110fe9af488a70c9180f7bce507dca3c0b2a905d4dea6d88d02c9b6c090e301c5d3f3a3d567c4aa8ccb2f87e4cbc51c9ea2e0c309b4e0f5c108fb93aeff06e592848302feb18fd502a1dbac810198e5d0914f81d1e929b1cfb714edddf90a97ebdf05a29f8702e3cbf77f90d570eec325cfc11ec99516c9a70187000701bb01b50100060ee0013ec51ebf220cc107001a01bb01ac0102000001070081000cc7299309861cb5a1e5c0c71186adf08d9107dffdca9d9f05d7b9fad9db02cad4c3b4b501c6b2dbd2d367f5ff9f8d2f9eae99e31cabe8c2d509b9a2ebc708ffb9d3f908b1c8b9c102ffe8c6d302e5edbdeb01e6a590e561000901ba01f382b303000a01ba01849f02000501ba01cdd371a4d525e1c71ec99516d4910e000801ba01a701000b01ba01c701001a01ba019d01010000149902000cc9299509861cb9e59c98c9118989c48edf07e19bcdc0f105d8adec84f502cb8999eafb01c6d2a98cfd6886c6a5a32fa5f1b3ed1cb0aab8db09bae3bdc90980f18af708b2f3bcaf0380a5d8fd02e6a6bee501e6c9e8cb7c94eea539f8d5cd20f8a19d6c000801b70104fee9f102a0fb837fe1fd71b6db25e7c91ec99516d7df17000701b5019ee902000901b501220cc903001a01b5019801000602ed01cd299909861cc2ec89c8cd118ec0ec91fb07e3d7d4889505da95cedba902cbf2c6d88701c791c481d168a7d4b1cf2fb4f7e8811cb9aea4e709bde4e1cd0983dff8f308b5c9c28b03819ffdd102e798c0d901d7c1f3cf6988dcb95a000501b801e4ebf903001201b8018ad155c1b725f3cd16defb0b000701b8019fed02000b01b801cd01001901b801148d02000507a701ff02000cd3299f09861cd0b6add0d31196d3e896e507e7b1ddf38b05dcf1a2dcf702cd90c9fbd901c7f0acb0cf68d9a9c4912fcbc1b69f1cc6f486f909c2a6d7d30988869ded08b9cacad50382d7b4cf02e8c3c3c701d8a8c29169badfe75e000501b501f3c0a703001201b501c7cf55c1b72685d316e9e50b000801b501b301000b01b501d301001a01b501fe010006038501d529a109861cd4f9e4a8d51199afbc98b307e8cfe196dd05dde594889102cdc5a0b29f01c88ff9eaf968e9f0caa72fd384d0a91ccbb5fcff09c3e7a9d50989bdd4eb08baf5cdc3038394c6f902e8fcc4c101d8cadca769cbb6a139f8d5cd1ef8b1e162001101d00180dbf955c1b7268bd516edb30c000701d001a1f502000b01d001d501001a01d001f9010100000d0514060512050212182907021401021016000705fa0113eb02000cdb29a709861ce2c488b0db11a1c2b89d9d07eca9eb81d305e0c0e889df02cee3a3d5f101c8eee299f7699bc5dce92fe9ce9ec71cd8fbdf9109c8a99fdb098de3f9e508bef6d68d0384cbfdf702eaa7c7af01d9b1aae969fdb9cf5f000501b50187868f03001201b50198f755c1b7269ddb16f89d0b000701b501a3bb02000b01b501db01001a01b501ea01020000000ce529b109861cf99599e8e511af8cdca5a307f2bffbb3ed05e5849ee1e102d0ead3e6cf01ca8ce5bdc969eea8fbd7308f9ea0f91cefc5adaf09cfecb9e50994f98cdb08c5cde4b30386fdd9c902ecc4cc9101dadcadd76ad0e9f161000501b5019fbdb103001101b50181fec955c1b726bbe5178aa30c000701b501a68502000b01b501e501001a01b501d301000504c4010cf929c509861da6b7bcd8f911caa1a4b5af07feec9c98a105ee8b8c91e502d4f9b4888b01ccc8ec84ed6b93efb9b330dabea5dd1d9cd8c9eb09def2edf909a3a3b2c708d2fc80ff038be190ed02f0fed5d501ddb2b3b36bf7cab55b000501b801d0abf503001101b80183c9ed55c1b726f7f917aeaf0c000701b801ab9902000b01b801f901001a01b801a501010000139902000cff29cb09861db481e0e0ff11d2b4a0ba990882c6a6839705f0e6e093b302d697b7abdd01cda7d4b3eb6bc5c4cbf530f187f3fb1daa9eabfd09e3b4e3ff09a7c9d7c108d6fd89c9038d98c7eb02f2a9d8c301de9981f56ca9cde364000501d701df80a303001201d70186eb55c1b72789ff17b9990b000701d701acdf02000a01d7010cff02001a01d7019801020000120f085b06290403060d0a000000102a0a081007360118010a1e000a02f1010d8329cf09861dbd88ce918311d7ebc8bdb5088582accabb05f2cec2e9e702d780e498e901cde6efa8bf6be6d2d8a131808ea88f1db3a2988909e6b6888309aab8c5bd08d9d38fa5038e92ecbf02f39bdab701deddb6a16ccafad75b000501b501e8e39703001201b501afbf55c1b727968317c0b50b000701b501ade302000b01b5018301001a01b5018f01000501b5010d8529d109861dc1cc84e98511dac79cbf830886a0afee8d05f3c2b4958102d7b5bacfaf01ce86bce2e96bf799deb73187d1c2991db7e48e8f09e7f6da8509abeffcbb08dafe9293038ecffee902f3d4dbb101deffd0b76cdbd19139f8d5cd1fedd4d10fe6dd9508a3c38b03e1cd8502a0fb830184c3e955c1b7279c8517c4830c9bd1068ed103aea501d5b96fe732e91ebf210d850a9509bd0983038101e701a5694d372321150f0b0705030113138b010101b200370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block35 (.nil))
      30 2644 0x1000601d9011a9ccda6efcb0fddfb97a9ad0b9ec5d9e6d70793b7fefbc3059fa987e38f03dfc1f3a29d02b192d4fec1029fdadee1ab01b78b99b2a70182e3b6dae55ff3caa0b93d83dde68d460065019301270bcb03001a038001af010bdb024ed5e7f4cee10bcb289709862bcbe7c8f71a93f1abe108dbfb8ecb08a6cd82f507dedd889d02e299d6a702ca9f82df01d4c2cdb139000501ed01869a932099cdd51281d8cb09b7df9504cce6c302c9b19d75e1a76de5df22eccb1ec99514f4ad26000701ed0195c102000501ed0139f71ebf1b0bcb07001901ed010bd701030000000bcf289b09861aa5d4949fcf0fe3b2bfacc90ba2b6ad9feb0795f485c2e705a190eab9c303e0e7b9dff902b1fc81ebcd02a0be8986af01b7cab4a6fb018390c9f7a16094d8ace53d98e6e2a92bdaedfd8b1a9cf597ed08defcb2cf08a9bbf0f107e1b38df96c000606fe01e393fafb02cb9184d309000606f901d58bfcfd01c6d782e501adea80e701989aebc713000501ee019d80f720a4dcd11287f4cf09bb809104ceb1e702caa2f97689fb6e8bd322f8cf1ec99514fbc926000701ee0196cd02000601ee018b1ebf2c0bcf06001a01ee019f01010000030f29181a150318021105010c0000001500060588010606e401d1289d09861aaa97caf7d10fe68e93ae970ba4aed6fcb507979288e6b905a284dbe4dd03e1ba9cfee702b2b0d8a29302a0efde98f101b7ea81e1a50183a793c5bf60a59fb2fb3da3aba0b72be2b197951aa1b78df308e0bd84d108aaf3a7ef07e2de90e702e3d18da502cbca85cd01d5b0d4e373000501e401a8b4a920aaa48f128b82d109bcd0cf04cf97b902cadbe7769ea56e9ecd22fed11ec99514ff9726000701e401979302000601e401951ebf270bd106001a01e40197010100000b1316431201032102170a10000704fc01178902000bd528a109861ab39eb8a7d50febc5bbb1b30ba89faab5c90799ce8faddd05a3ecbebb9103e2dfe3bcc302b39a858f9f02a1d388bdf501b8a99cd5f90183d4a6e1fb60c6adbfa72bf1b7cba91aaabaf9ff08e3bea8d508ade295eb07e5b496c302e4cbb1f902ccbc87c101d5fa84af7c94eea542bf9b8d20b5b38b12919ed509bff1cb04d0e2dd02cbcdc376c6f96ec4c1238ad51ec9951586b3019e000701c801989f02000601c801a91ebf260bd506001901c80117880102000016f102000bdb28a709861ac0e8dcafdb0ff3d8b7b69d0bae88a7cba7079da89998d305a6c892bcdf03e4d88d998d02b4b888b2f102a2e887f5bb01b9888584f760f882d1e92c888199c71ab880dc9108e8809edb08b288bae502e682e8f702cde78aaf01d6e88be1018f87cdcb47cdaecb20c689c513c3d2c30a9dab9d0183000501cc01ccf88d7783f76efdaf239cdb1ec99515919d12000701cc0199f102000501cc013ac71ebf240bdb07001a01cc01f001000804e50116c502000be728b309861adbfda4bfe71083feafbff10bb9daa1f6e307a4dcaceebf05abffbabffb03e8c8e0d2a102b6f48efa9502a59286e4c701bac5d5e2f361dbacf6ed2cb594b6831ad38ca0b508f1848ae708bad584d959000601d701e8f1d6f304000601d701909a99974896de9720e7b6b913d7d3ef0aa7e8f114000501d701cfcda177fdf36fef8b23c0e71ec99515a6f112000701d7019d9502000601d701831ebf240be706001a01d701c4010200001304190f080106261c16020512020e14000a0c87010bf328bf09861af791eccff31094a4a7c9c50bc5ac9ca29f07ac90c0c4ab05b1b6e2c39703ecb9b48bb502b9b095c1b901bc83a6c0ef62bed79bf12ce2a7d2bf1aee97e4d908fa87f6f308c3a1cecd4f000601c201ebe0c4ef04000601c20191ace4e348e08de32188e3ad13ebd59b0ab2a6c514000501c201d2a2b578f7ef70e0e723e4f31ec99515bcc512000701c201a0b902000601c201bf1ebf230bf306001901c201169902000504bb01ff02000bfb28c709861b899fc7affb109f92f7cffd0bcd8dc394c707b188cdd2f305b586a7efff03ef84c186ed02bb82ef9bd101bd81dcaa976380f3b4c92d80b4bae71b809fbcf109808abefb08c8ffaac552000601c001edd58e9704000601c001928ec1eb499182eb219f81a513f980e30ab9a4fd14000501c001d485ed79c9976bf6f123fcfb1ec99515cafd12000701c001a2d102000501c0013be71ebf230bfb07001a01c001fe010200000107008115d702000c8728d309861ba4b48fc08710afb8efd9d10bd8dfbdc08307b8bce1a8df05babdcff39b02bdbef5e2f501bebfad889363e49dd9cd2dadc7d7a31b9bab819509898eab8708d1cbf4b956000601b901f0c3fc9304000601b90193a18db749dab2b721c0ae99148d828f0ac3e2d114000501b901d6db817ac3936ce39524a1871ec99515e0d112000701b901a5f502000601b901a31ebf220c8706001a01b901d601000507bf010c8d28d909861bb1feb3c88d10b7cbebdebb0bdec8bad5e107bc96eb93d505bd99a3f4e902bedcf986c701bf9e95b7916495f2ec8f2dc491a5c11ba8f0e3a7098dd0a18d08d5f299b349000601bc01f1fbb39104000701bc01c795f503000901bc019782e50ac981bb07000601bc0185cb7b80916d99a724b38d1ec99515ebbb11000701bc01a7c702000601bc01c11ebf220c8d06001a01bc01c30101000015b702000c9128dd09861bbb85a0f89110bd8393e1d70be2b98e8ef507bed2f1daf905bf8186cb9d02bfc6a5f3d301bfddb0abe564b780f8bb2dd397d9d51bb1f4cfb30990d1c59108d8e187af52000601bc01f2f5d7e504000601bc019efbca9904000901bc019dd8c90accc0d707000501bc01d8f7a77ba8e56dbdb324bf911ec99515f2d712000701bc01a8d302000601bc01d51ebf220c9106001a01bc01b601000501bc01a502000c9728e309861bc8cfc5809710c5968fe6c10be8a28ba4d307c2acfbc5ef05c1dcdacceb02c0e4a997a501c0bc98dae364e8d68afd2de9e1a7f31bbfbab1c5099593bb9708dd87aca94c000601bc01f4ad8ee304000601bc019fca98cf04000901bc01a7d99f0ad1dfc107000501bc01daa1f17be5e36df3c524d1971ec99515fdc112000701bc01aaa502000501bc013cf31ebf220c9707001a01bc01a401000501bc018d02000c9f28eb09861bdadd9fe09f10d084dfecf90bf083b296fb07c7a588d4b705c5ac9ff9d302c2b782f1bd01c1bacec48b65aaf2a3d52e87ee909b1bd1c289dd099b96839f08e2e588a14c000601d201f6a1d88b04000701d201b3819703000901d201b584e70ad8ddf907000601d20185a97cb78b6ebbdd24e99f1ec995168bf911000701d201acbd02000601d2019b1ebf220c9f06001a01d2018c0102000015031717020f082809020d0504010e14000701c101158102000ca328ef09861be3e48d90a310d5bc87f0950bf3f485d08f07c9e18f9bdb05c79482d08702c3a0afdec901c1f9e9b8df65cc80b0812e96f4c4af1bdac5f5e9099e97a7a308e5d3f69d06e592848302f79bfcdf02a1dbac8101a0e7b5bb4f81d1e929b1cfb714bbdacb0adc9d9505a29f8702dcf7857cdfdf6edfe924f5a31ec9951693950c9bd1068ed103adc901d5b96fe73daf1ebf220ca30a9509bd0983038101e701a5694d372321150f0b07050301131580010201ba00350101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,1,true⟩],1427,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block36 (.nil))
      21 2893 0x14061803011305121d27090102120401101100061db401010c0c400503210f0e08030c00000e000a06d801b1020003000601dd01199dedabcf930f91f4e6fca50ae89cc9c6bf06f0efa395cb18000601c50103cdb498c29506000601bf010294ec8edaf306000601b9017deba9cc9d05000501b4013adce09b8505001901af01050385014c01aa01280b9303001a03aa01b0010cdb024bd9c882edb90b9327df09860585fca2a9b702a5cfe1879901b096a0d18f5ca484f3d129f98deedf1995bbc2b908b1e9969307febcffad07b9a8b89502d4e9d58f02bde2e88701ccbfb38950000503bb01c6fb9b1efdfc8d11aad093098a91cd04b6c8cb02bcf99571a88f69d38721c4931ec995148fa526000802800199010006028001df1ebf1f0b9306001a03bb01d80104000019a7020009000602930119a2b0e2a7950f94d0bafdf30aea94f3a38906f28da6b99d18000601fb0103ce86fbe18306000601f50102959de3edb506000601ef017e81f39abb05000501ea013ae7a4d99305001901e50106e5928404000b01e00102a1dbac04000601db0101bef78be705000703d301a2f5bd0188b0bfa508000503d3018acae156e4d6e94f81d1e90b003901bb01300b9503001a03cb01a601090407040e0e18010723020301020301010112054be792a6f5bf0b9527e109860586f093d4d102a684b7bddf01b0b5ee8bb95cb4cbf9e72a80d188e91999fdb8bf08b3a9e89507fff4b6ab07bad3bb8302d5a6e7b902be9be98101cce48aef61000503c901d2aecd1f83c3cb11adde95098be28b04b7ae9d02bdb28371bcb969e68121ca951ec9951492f326000702900186df020006029001e91ebf1f0b9506001a03c901d3010400001e010317030f2115030c241301050e14000903cb011993020004000602890119abb7cfd7990f9a87e3818f0aee85c6dc9d06f4c9ad80c118000601f10103cfacc29edf06000601eb010296818e92b906000601e5017eaf86b6f705000501e0013afcadd5af05001901db010503cb010a01d6010509ca010501d10101bfbbc09305000509ca010192d7a9e10188e1ad090005119a015dabf7d504003901b9012e01001b01b9011992010102040402070310075f01080810100110054c82a6ef85cb0b9927e509860588d7f6ab8502a6ede4aaeb01b0f589808d5cd5da86932a8fd7bcfd19a381a4cb08b6ab8c990882e3a4a707bda9c0df02d6a18c8d02bf8deaf501cdadbabb7c94eea53fe995b11f8ed2c711b3fa99098f838704b8f9c102bea3df71e58d6a8bf521d6991ec995149a8f018b000701f50187eb02000501f50137fd1ebf1f0b9907001a039f01c9010400000405092403140256241816080607050115000a09c10118f5020004000601dd0119b981f3df9f0fa29adf85f90af3eec3f1fb06f8a3b6ebb718000601c50103d1a4ebfba906000601bf010297968dc9ff06000601b9017ef2e3a1d105000501b4013b9bfb8fd905001901af010505ff014c01aa01280b9f03001a02fd01f4010cbd024cab85db9ddd0b9f27eb0986058bb3caacd302a88be7cebd01b1d3f1af8b5d87af98d52aa6a18b9b19b0c786dd08baed829f088789c9a107c1aac9a902d7d8c38b02c0b8ede301ce9bc1ed50000501d3018bafc71f9fa98111bda49f0993f4c104bbaab702bfcea972a28b6ac4e321e89f1ec99514a4f926000701d30189bd02000601d3019b1ebf1f0b9f06001a02fd01ba01000512e3010601d80119cb8fcebfa70fad89af8cb10afbcfeae4a306fd9bc3f9ff18000601c00103d3eff8f6e106000601ba010298dce2948706000601b4017fcd89dac905000501af013bc68d889105006501aa01270ba703001a039101cd010cab024ce1aeebbdf50ba727f30986058f838fd9bb02a9dec1a8d501b2d2a798b35dc9cbb1ad2ac4adf3c319c2cedef508c0efcaa7088ce7a59907c6d6d4e102d9cd8cb302c29cf1cb01cfaea18550000501e701b8fd8f1fb5c6f911c9dca7099ab6b904bec0ff02c1b1e172f3b36b90cb2280a71ec99514b3b126000701e7018bd502000601e701c31ebf1f0ba706001a039101a6010300000006000601ec0119d496bbefab0fb2c0d78fcd0affc0be9db706ffd7cac1a318000601d40103d595bfb4bd06000601ce010299c08cb98b06000601c8017ffa9cf78505000501c3013bdb9684ad05001901be010506bb010a01b9010506bb010501b40101c1efabd901adea80e70a003d01aa012b0bab03001a03ac01bb010c9f024cfcc3b3ce810bab27f709860590eaf2afef02aac7ee95e101b391c28d875dead9bdd92ad3b4a7d719cbd2cb8108c3f0eeab088fd6939507c9acdabd02dac7b18702c38ef3bf01cff7d0d1500005028201cfe3f31fc0d5f511cff8ab099dd7b504c08ca302c2a3bd739c876bb6bf228cab1ec99514bacd2600070282018ce1020006028201d71ebf1f0bab06001a03a6019d0103000012090534140416022f0d01010503020110000000080907270803011818030c0918050a0a102a000a06a8010601d90119d8d9f2c7ad0fb59cab919b0b81b8e7fa810780f5cde4f50591dee3db8903d5e8a2d3ab24000601b5010299f1e1cbcd06000601af01018090e6c5a306000501a9013be5dac2bb05006501a401270bad03001a038a01b1010c9f024d8a8dd7d6870bad27f9098602aafcc4cca701b3b18fc7b15dfba0c3ef2adaf7c1e119d094c18708c5b1c0ad08918dca9307cad7ddab02db84c3b102c3c7f4b901d09ca8b74a000501e601db97a51fc69db311d386ad099fa7f304c0f1f502c2dcab73b0b16bc9b92292ad1ec99514be9b26000701e6018da702000601e601e11ebf1e0bad06001a038a0198010300001897020009000601e80119e6a496cfb30fbdafa796850b87a1e58fdf0784cfd7cfeb0594bab7dcd703d7e0ccaff524000601c401029b86e1839306000601be010180d4c3affd06000501b8013c85a7fce505001901b3010503ad010a01ae010503ad010501a90101c2f894b105003d01a4012a01001b01a4011896010c8d024db2ecc3ee990bb327ff098602ac9ac7eff901b48ff7f6af5eacf5d6b12af1c18fff19dddaa39908c9f3b6b30895b3ef8d07ced8e5f502dcbbfaaf02c4f2f7a701d18aafe97c94eea540fdb1bb1fd6f3ed11dcb0b309a499ad04c3a2eb02c486f573edaf6c82a722a4b31ec99514c9857600070284018ef902000502840138ff1ebf1e0bb30700190284010c8b0104000009161702010e210b0c270b1100051001400101153c1b110124020a010c0d000a0686010601e3011a81b8dedfbf0fcdd59f9fd90b92f3dfbb9b078c83eba5d70599f1dfdff303dbd19fe98902aed6ceb79d029db0dff29f30000601b3010181dbfd85b106000501ad013cc4c2f1b905001901a80106e592848305000a01a30102a1dbac81050042019e01290bbf03001a038901e1010bf3024e84aa9c9ebd0bbf288b098601b5cdc8d4ab5f909ffbb52b9ed4acbb19f8e5e7bd08d2f7a2bf089e80b98107d6daf78902dfaae8ab02c7c8fd8301d2e6becd44000501eb01c1e5e71ff8a0e111ef84bf09adfca104c884d702c6dc8974e7ab6cf48322c8bf1ec99514ded926000701eb01929d02000601eb01bb1ebf1d0bbf06001a038301f0010300001b0702121e291a021d070f010c12000702f40117b9020004000601d9011a9889f097c90fdb9fc3a7df0b9ccdb08a8d079299fbd7f1059eb596b7f503deef9083af02b0ddfec7fb029fa989cee901b6ebcbf7fd0182cced8cc73c0005019d013cf999a7ff0500650198012701001b01980117b8010be7024ec89dd0c6db0bc9289509865fe3839aa32bc4a4aeed1a8fafb5db08dababcc908a595cbf707ddb285af02e1dcc3fd02c9e681e501d49df5cb7c94eea541fae6e12094869711fecac909b68ed704cc80f102c8f8af75ccfd6dd2e522e6c91ec99514f0df0c9bd1068ed10394fb01d5b96fe739ed1ebf1c0bc90a9509bd0983038101e701a5694d372321150f0b07050301130bdc0104019c00230101000100
      (by decide) ⟨713, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block37 (.nil))
      22 2566 0x1f87020004000602920117adf7d996a9060006028c010a81b3a69bed06000c02860103ab918cdecf0600060280010280a3ee85c906000601fa0174beec99e705000501f50136aeb2bf9f05001901f001050db0010a01eb010510da010501e60101b0c086c305000610da01879bf1f17e8996f97c94eea556868ea5509d8ecd4f81d1e918003901c7013001001b01c7011f860107050101101019020202010915040605030112054689e78bc2fb0aa926f509860e81fb82a6ff06afb7f5b4d104d5feabb7d5028fe7fcbc9b01a38b97bddd55b6cfacc326eaa488cd17a695d1fb07e2879ba907b2c39d9706f2c0a0cf02bbc189dd02a695b5c501bda785eb56868ea53aead7c11cd7afb71085e9a908b3e7f7048cbdd102a5b3cf68f2dd61e6c51f85a91ec99512cfff0199000701f201e99b02000601f201cd1cb7210aa906001a03a801c301040000020202263702170109031901090313000606b10101070081000000001ed102000c000601d80117bbc1fd9eaf06000601d2010a879ca3b1cb06000c01cc0103ad89b6bb9906000601c6010281b8edbd8f06000601c0017582c984c105000501bb0136cdfff9c905006501b6012701001b01b6011ed0010fb50246b2c5f7db8d0aaf26fb09860e8a8dfeabe906b391ff9fc704d8d9ffb9a3029185ffdfed01a3e9ffecdb55e8a4bf852780edd6eb17b3dbb48d07e6c991af07b6e9c29106f6c1a99902bcf8c0db02a7c0b8b301be958d9d56b891d33b8cf1d71ce885f1108f93af08b8d9b1048eeec702a6de9969afdb629fb31f97af1ec99512dae90188000701d301eaed02000501d30133eb1cb7210aaf07001901d3010fa8010400000007000601d8011888bc9ef6d106000601d2010aa899e8d7b506000c01cc0103b888cdc7e706000601c60102888594f7f106000601c0017882acb6bf05000501bb0138818c99b705006501b601270ad103001a03a101c3010ea7024899b4dce3f30ad1279d09860eb8a492c79706c890b6fdb904e88c8697dd029885bcff9301a883a4cca55881dca7fb2880e492951880bc8af308809483d107cf97e8ef078d9cd9e702c587f8a502af89c8cd01c384e1e35c000501eb01cedba91dc6c58f10c481d108d4b1cf049caeb902aea4e76c89a564e1cd1ffdd11ec99513989726000701eb01f49301d5b9689f35951cb7210ad10e001a03a101a1010300001a061221010606160e171b0c0a0113000b10b4010601d801189686c2fed706000601d2010aae82e5ed9306000c01cc0103ba80f7a4b106000601c60102899a94afb706000601c00178c689a19905000501bb0138a0d9d3e105006501b6012701001b01b6011c99010e930248c293c8fc850ad727a309860ec0b78ecc8106cbeac0e8af04eae7da99ab0299a3c0a2e501a8e28cfba358b3b1babd2897ade0b3188e81ed850884d5f9d707d3be8de907919de2b102c6bfafa302b0b4cbbb01c3f2e9957c94eea53cf0f5bf1dd79bc910cdabd708d9a389049edfaf02afcfb16cc6a3659abb208fd71ec99513a3810188000701f301f5e502000601f301b31cb7210ad706001901f3010e8c010300000d1a0a0d01301304011802110413000b0d93011bf1020004000601dd0118a3d0e786dd06000601d7010ab3ebe382f106000c01d10103bbf9a180fb06000601cb01028aaf93e6fd06000601c5017989e68bf305000501c00138c0a78e8b05001901bb010503aa014c01b601280add03001a03be01f0010dfb0248eaf2b594970add27a909860ec8ca8ad0eb06cfc4cad3a504edc3ae9af9029ac1c3c6b701a9c0f5aaa158e586ccff28adf7aed1189bc7cf97088997efdd07d7e4b2e307959eeafb02c7f6e6a102b1dfcea901c4e0f0c75c0005028801938fd51de7f28310d6d5dd08de94c304a190a502b0f9fb6d83a165d3a920a1dd1ec99513adeb260007028801f7b7020006028801d11cb7210add06001a03b801f8010400000e0511021a080810130203300209010a02011218000a03b0010601f10118b5dec1e6e50ed3b8dad7a30abbcd89f59912000c01df0103bec4adfcb306000601d901028bf5e8b18506000601d30179e48cc4eb05000501ce0138eab986c305001901c9010509e6010a01c4010509e6010501bf0101b8c297d701adea80e7018dae828d0f003d01b0012c01001b01b0011bbb010ddf0249a19bc5b4af0ae527b1098606d4bcd7e1ed04f192f3c7e1029c949da0cf01aabfab93c959a7a2e5d728cc8496f918adcfa7af088f9ab7e507ddc28edb079acaf6b302c9ebafc902b3c3d29101c5f3cfdf7c94eea53dc0dd9d1dfe8ffb10e38de508e4d6bb04a4a6ed02b2ddb36dd4c9669f9120b9e51ec99513bca30182000701e701f9cf02000501e70135f91cb7200ae507001a039701dd0103000049030f063104110302010a10000a06b6010601d80118debdadfef70eebf1cee5e10acd8881b6b312000c01c60103c4adab929106000601c001028fb4e6d7d706000601ba017bafa384f905000501b50139c9a1b5c105006501b001270af703001a039b01cb010dad024a9bb889fce50af727c3098606dfcaf5a2cf04f9a5efcccb029feea78bc501acdbe4a0c35abca29d9d298fe181d318d6a0cde5089ce099f707eab4fdc907a6ce909102ce91d4c302b7c4dadb01c8bde5f556000501eb01a7abdf1eb093a910ff8bf708f3aae904abb9cf02b6dd916f8bc367c9db20eff71ec99513dce126000601eb0102fec503000501eb0136d31cb7200af707001a039b01a5010300001c040216044304070d030218030902080201121800070397011a93020004000601d30118f58ebfb7810ef9bbf2ede70ad6e1d285a512000c01c10103c7cb9bacb706000601bb010291ad90b4a106000601b5017ca0938c8f05006a01b0012601001b01b0011a92010d9d024adfabbea5830b8127cd098606e5e185d4e904fde9a6a4cd02a1f5d79ca301adf9e7c4955b8f85bc8b29b5b1848518ecea9c8308a4a3b48107f1ca90bf07ada59eb702d0c3b09502b9e1dfbd01c9f59cf37c94eea53ee0acd91ecbf8df118ed28108fbbd9f04afb5e902b8f9b76ff19568a8bd218e811ec99513eee70182000701f50181a302000601f501851ebf200b8106001901f5010d890104000014050201491801180f0b120102020e15000a038e010601e2011994e6be9f8f0f8cbdbef9890ae4abf68dab06eeb39ccea718000601ca0103cc8ed284b906000601c401029488e4b5ef06000601be017dbe96afe105000501b9013ac7d79ee905001901b40106e592848305000a01af0102a1dbac8105004201aa012901001b01aa0119c5010ce5024bbeb3baddad0b8f27db0986058494bfd38302a4e6b49a8d01afd785dcbb5c82f6e7a529ea87bacb198cb7d6ad08aee7f28f07fbce91b107b6d2b2b902d3efb0bb02bcf0e69301cbf683bd7c94eea53fb094b71ef2ed9111a4b48f0986f0d104b4fda702bc87b970ffbb69ad9321b88f1ec9951488890c9bd1068ed103858d01d5b96fe737cb1ebf1f0b8f0a9509bd0983038101e701a5694d372321150f0b07050301130ce2010301ae00250101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,2,true⟩],1823,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 310 0x11810200050601f70100053101e1020404140d0a171e18180f08020c0510df0213040104101903080623031811070d0a0101122600057201cd0100050601c50100051f01c1021103101d180710010402191804150e0510bf0203000010bf1a00050601b90100054701b7020402012f091166112c070b09020110000501b10110ab0214042d060118110718110401020c0508100510a90212041605090b2d04330a030404040e05040000109b2d000506019502010000108d0700052101f9021106011811010501042506041202010110050ff71600052901f70100050601e5020100000fe30203041806110118482709280701030113010112050fe1020300000fcd023f02070f09140413051106012c040d04030512050200000fc7020c0302040210092409181b14110c0e05025000430101000100
      (by decide) ⟨911, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_11Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block39 (.nil))
      35 299 0x1393021107180f080504041d042e040e0c1100051c01138f0200051c01dd02100d321904301101050c0202090f000601b00112d50200053501d102060202021f12020e5e1e1c02180c0409100512cf02030106070f02130518183c0103010402012800073501bd0100053501a702080a030418150a111818181402010101100512a502042b012d0101011716030202080104020501120504000012a33000050601910201000012830700051e01f902041308300e05010311010502180d0b01101300051c01ef0100053001e5021001180a111814042e0f040403010e1100051401c7020a051a440a2a0c01060202020c0502000011bd1500050601b70100050601b30201000011a1020a0f051c18100818180303050d010e05119f02030000119302012200450101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block40 (.nil))
      36 211 0x15c70200050601bb0100050601a90100050601057e011585020204590f070943491b0e0a020c0515811300052301ed0100053a01e3021e1806140414041104021924020301030301120514e11800051701bb0214261404090c0201171b13040c0514b91200052101b10100052101a10214040b3f0b010b1918020c03010302021005149f02030000149d1c00050601910201000014830700050601fd0100052101ef022622180f09110301031814040d080301100513eb0203000013d71c00050601a902010000139b02010900470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block41 (.nil))
      36 382 0x19b7020305010115030e031801621804181e13100519b5020f030711060130150207101705170e0519b30205000019ad020100001999020809190e0701171b181a0c0301020401100519954b00051d01fb021b080118081004140c0903111f0213010201120518f70203000018d31e00050601c10201000018b702020101071111091204601204300404080a1900062001189d0200053d01e7021a040516120508250601181a0a0105050101120502000017bd020202013f040202660a0204020218180d0b01120517b90203000017b53800050601a502010000179d021301061608110114040b0c3f030205011005179b0205011c0e052e02010413011d0d070e05179902050000178d020711120630241901030103040c0517894600051f01f50201000016c9020204051418171205320c020406010e0516c71a000519019f02132b1a12010e19180210030201010e05169b0203000016830201000015db020106181829010302010c0b0111070b0e100515d902033700450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1301,1,true⟩],1823,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 302 0x11810200050601f70100052d01e1020d0c0b262906370a03060a0510df0212070605141705290201100812060910102200057001cd0100050601c70100051f01c102050c1d020118150303010f0203010e0510bf0203000010bf1a00050601b90100054501b7020f050309590316020e0d0608070110000501950110ab021005031705300b0d1420080507010e0510a90237140911020116013103040207090e05040000109d2b000506019502010000108d0700052301f902380e02042507151b18140305010e0103010112050ff71800052701f70100050601e5020100000fe302120930190a070501191008040508020610050fe1020300000fcd02013704052b010809071803060e020e050200000fc7020a0219111b045e111110140403060e021005024c00430101000100
      (by decide) ⟨911, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1301,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block43 (.nil))
      35 307 0x139302062123181301032d0602050305060112000601e201138f0200052001dd020b035708010c0c1602020703040105010113000601900112d50200053301d1020c08040c160d07124602031302010e0512cf02170104270401042803191704030307050202122800053101bf0100053101a702020c041907121c020d0b1b0114010e0512a5021a04141829010203012b040103060709100504000012a32c00050601910201000012830700052001f9021f0d1d0617021501010118110902050c0301121500051a01ef0100053201e502070652010401012c09050d030c0f00051801c702171109181811031b01041403060c0301100502000011bd1900050601b70100050601b50201000011a102331906110302010123080509020606021005119f02030000119302012400450101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1301,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block44 (.nil))
      36 246 0x15c90200050601bb0100050601a90100050601910201000015850202091f181848300d220108010e020e0515811a00051b01ef0100053401e3020d151a0c2f2d041008010a0514e11000051901bd023a020b2d4c0b08080d01050101010e0514b91400052101b10100052101a1020f0d180b01180c171107011a040b07011005149f02030000149d1c00050601930201000014830700053c01ff020b01010118461a3c0c07392018010e0513fd1400051d01ef02060b01042d01042f011c0a060409010d0101120513eb0203000013d71e00050601a902010000139d020c0402200801a50b2802070a05139b02031900470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1301,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block45 (.nil))
      36 522 0x19b902000b9327df098601eec0b584d6954fc091d6f2874bd9c882edb946ca949c9f81199dedabcf9317c3b1b48aab0f91f4e6fca50998d1d994d104daa3bdceef02a5cfe187990195e0c0f0814eb8d2df9f29f98deedf15b2adebb708b1e9969306e592848302d4e9d58f028e8f82890188988883449591831efdfc8d12cbcabb09deb9a504f4d1bf02bcf99571a88f69d38721c4931ec995148fa50c9bd1068ed103869901d5b96fe737df1ebf250b930a9509bd0983038101e701a5694d372321150f0b070503011319b80102000019ad02010000199902121323101409021917040e080c05199501e900051901fb021608022f01250b101010030e07010e0518f70203000018d51a00050601c10201000018b9026010200b0a030305010106090c05020000189d1b00053501e902430718150102060c02041b060f010e0502000017bf021101084a160117150509010606030e0517b90203000017b53000050601a502010000179d020a0208020202440a42020f080c05179b020638170d05120d1c050708010c05179902050000178d026b0704020a220e2003021918090d0201100517894400052301f70201000016c9021208060f073f0b1602180208020504010201120516c71e000517019f021d0b270110080a3d0a0801070c05169b0203000016830201000015db02020e180b0b1a17013208060106020e0515d902033300450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block38 (.cons rankEight1155Head1213component_11Block42 (.nil)))
      25 2159 0x20bd0200080bcf0101e9c9f7cec4a94dedfd9a96e34a91b9e6e6dd1300060d880118db93a2a29f0600060bb0010ee9f1fafaf906ded6dae6b70c00070d82019fc7c8f7bd05000b0d8201298a9cda9b0500050bcc01089bd2c59f0500050bc701050bd1010501d401420bd1012601001c0bd101bc0102000020950700080d9d0101eaa5dbd89aa54e8cc99db3b74aaecacac4891300060f960118e4ee98ec830600060cfe010eefdbdbdab506e1a9d89dbb0c00070f9001a0b8c889e905000b0f9001299aaeef8f0500050d9a01089eefe3830500050d9501050da4010501d101050da9017cde948b3eb7b58b1cb0bb851183bd8308f0b1f31400050dcc01b5f6ab67e4b767a7b909001b0dcc012601001c0dcc0194010200000500070f9c0101ecb987f59c994ee8ada789b34b85fcf5dc8d1300061182011981fefcc9af0600060efd010f8198fdf8e906e9a2d0c2c70c000710fc01a38bc5c0ed05000b10fc0129cae5adeb0500050f990108a8c7bcaf0500050f9401050fa3010501d101050fa8017df0dfd73f80e4d71cd1e7f91197beaf10000501d1018bd7ff03000501d101deb367a7b905001b0fcb012601001c0fcb01a101000601d101a926f5098601ece6f9fa87974ef7d3a8d7dd4b94c5a7cae34689e78bc2fb1986ecb7eea117adf7d996a90f848deea8c706eacc8f9e8904d5feabb7d502a3c4858a8301a38b97bddd55b6cfacc329d2eeb8a517a695d1fb08aa968ba107e2879ba902bbc189dd66000601d101bda785eb7e8996f93f8d81f91cd7afb7119ae9a114000501d1018cbdd102b5f6ab68f2dd67a7b91f85a91ec99512cfff16000701d101e99b02000601d101cd1cb7260aa906001a0dfa018f01000601d101af26fb098601edf0d088c8914fa5c5adc2db4bc09ebd96e546b2c5f7db8d1995b4e9dcf717bbc1fd9eaf0f8cecbfb7e106eec8cbb0cf04d8d9ffb9a302a4edc3e5c501a3e9ffecdb55e8a4bf8529eb89d7d317b3dbb48d08af81f7f707e6c991af02bcf8c0db66000601d101be958d9d7ed2bcdf3fb1d9df1ce885f111a4e9f714000501d2018eeec702b5f6ab69afdb67a7b91f97af1ec99512dae916000701d201eaed02000608d901eb1cb7260aaf06001901d2011ed901010000000ad1279d098601f3fce2dae2ef51a9cbc8f6a54db7ed8cf09b4899b4dce3f319e7f9d9d0891888bc9ef6d10fbeafb5e39f09ee8084fe8904e88c8697dd02acadfcc1bb01a883a4cca55881dca7fb2af4a489ad1880bc8af308cabab58908809483d102c587f8a502b6ddd2b901c384e1e30181f1e8a14181cba11dc6c58f11ddc38908f0b1f3049caeb902b5f6ab6c89a567a7b91ffdd11ec99513989701a40007078701f49302000507870135951cb7260ad107001903b8011ccb010100001ca1020709020202020e0a2f011602151d1003030112051c9d1f00051f01f7021a020101060b0627101404110718020a0209010114051bf3020300001bc30220020217190e09010b0d111f0d09010210051bbd3500051b01d302390d190118090f181502010c0c02100710051acf020300001a99020e0a1818080e11060318250c0c051a930203000019cd02170541070701280d090101010c0519c7020346002001010e0acd011a02031d2e021602170f1d060c000b03a201b3020003000601d801178598ecfe9706000601d20109eff8aedad306000c01cc0103a5a88fc8f106000701c601fce4efdef705000601c00172f3d5d9d905000501bb0135cfca90a105006501b601270a9703001a03cf01b20110a102458fcac6fac50a9726e309860de9c28e98c106a4a9d7f3ef04cdebafb2eb028c8df2d1a501a0eedeb0e354a1cff4fd26a6c79df316fdc4abc507d4c1b99707a5d0aea906e6bd86f102b79ae4e302a294acfb01badcefd554f0849b3a8488ff1ca5ac890fe9eb9708a593c90485aaef02a1b3f167bbe360bbfb1ecf971ec99512afc108acef05d9d902e4a501c781689f32f31cb7210a97019c001a03e20199010400003e05052008201501320215020c120009079001208b0200040006029801178e9fdaae9b06000602920109f3e98293e706000c028c0103a6cdd686cd060007028601fdc89a83fb05000602800173a0e8f69505000501fb0135e4d38cbd05001901f6010503d0010a01f1010503d0010501ec0101aed0cfa905000603d00185e4baf37cde948b08000503d00191b18f4fb0a4874f81d1e93eb7b58b0f003901c9013101001b01c901208a0106072006031902030d0309090602010101010102140545aadf8f8ad10a9b26e709860deef9b69bdd06a6e5debb9304cfd392899f028cf79fbeb101a1adf9a5b754c2de81a926b5cdd2871786c897d107d7c2dd9b07a8bf9ca506e9938ccd02b89589b702a386aeef01bba69fa15591b18f3a9aefe31cb0bb850ff0879b08a8b4c50486f69302a2a5cd67e4b760e1ef1edb9b1ec99512b6dd019b0007028701e5b1020006028701871cb7210a9b060019028701108501040000010700811f9902000e000602850117a9b4a2bea706000601ff0109ffbafcbfa306000c01f90103aabea9bfe106000701f301fff298f38705000601ed0174a8a2cbc905000501e80136a3ee819105001901e30106e592848305000a01de0102a1dbac8105000501d90101b09decad01adea80e7018781d7df7df0dfd77c94eea555f5b7eb508dc8c34f81d1e93f80e4d727003901b6013101001b01b6011f98010fcd0245fc9ce7baf50aa726f309860dff9faea5b106ae99f290ff04d58aba8cbb028fb3a685d501a2ebca83b355a688a6ad26e2e0eec317a1d3dbf507e0c6c9a707b18be69906f1959de102bb83f7b302a5dcb4cb01bd82ae8555f5b7eb3adfa48f1cd1e7f91082dba708b297b9048bd7ff02a4fae168deb361d3cb1effa71ec99512ccb10c9bd1068ed102e8d501d5b9689f33c31cb7210aa70a9509bd0983038101e701a5694d372321150f0b07050301130fcc010401ba000d0101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_11Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block47 (.cons rankEight1155Head1213component_11Block46 (.nil)))
      25 2117 0xa9726e3098602eafbb186aae701d9e3d0d0ccf148cbf09aeefb458fcac6fac5178598ecfe9715bddaee89cf0de9c28e98c1099ab99cf1eb04cdebafb2eb028c8df2d1a501a0eedeb0e34ec88abae526a6c79df315b6c8d5ed07d4c1b99707a5d0aea902b79ae4e302a294acfb01badcefd573000501d2018488ff1ca5ac890fe9eb9708a593c90485aaef02a1b3f167bbe360bbfb1ecf971ec99512afc108acef05d9d902e4a501c781689f32f31cb7260a973b001a01d201bd01000601d2019b26e7098602ec8a80e2ccab01dab99a87facd48e8b3ada8ef45aadf8f8ad1178e9fdaae9b15c693aa91f30deef9b69bdd099e88a4ac9f04cfd392899f028cf79fbeb101a1adf9a5b74ee6f9f1f126b5cdd28715befeaad907d7c2dd9b07a8bf9ca502b89589b702a386aeef01bba69fa171000501cb019aefe31cb0bb850ff0879b08a8b4c50486f69302a2a5cd67e4b760e1ef1edb9b1ec99512b6dd26000701cb01e5b102000601cb01871cb7260a9b06001901cb0120950200060b9d01a726f3098601dcb9f6ae83e149bdfce4d6cb45fc9ce7baf517a9b4a2bea715dfbcdeaadf0dff9faea5b109a8f5badbbb04d58aba8cbb028fb3a685d501a2ebca83b34fc3c8979526e2e0eec315d89fa99d07e0c6c9a707b18be69902bb83f7b302a5dcb4cb01bd82ae856a000501ce01dfa48f1cd1e7f91082dba708b297b9048bd7ff02a4fae168deb361d3cb1effa71ec99512ccb126000701ce01e8d502000601ce01c31cb7250aa706001a01ce01a3010100001f9102000aa926f5098601dce4db89dacf49cc9eadf3c54689e78bc2fb17adf7d996a915e3d8fcaef10e81fb82a6ff09aadcfeb8d504d5feabb7d5028fe7fcbc9b01a38b97bddd4fd2fff2db26eaa488cd15dcba93d307e2879ba907b2c39d9702bbc189dd02a695b5c501bda785eb73e1eecd3aead7c11cd7afb71085e9a908b3e7f7048cbdd102a5b3cf68f2dd61e6c51f85a91ec99512cfff019f000701d201e99b02000601d201cd1cb7250aa906001901d2011f9002000603a001af26fb098602f1d38faff3ff01dde5899cdf9949f78389cab346b2c5f7db8d17bbc1fd9eaf15f0add6bba70e8a8dfeabe909b093c9d0a304d8d9ffb9a3029185ffdfed01a3e9ffecdb5081a785ad2780edd6eb15e98ad2f507e6c991af07b6e9c29102bcf8c0db02a7c0b8b301be958d9d73e1eecd3b8cf1d71ce885f1108f93af08b8d9b1048eeec702a6de9969afdb629fb31f97af1ec99512dae9019c000701ce01eaed02000501ce0133eb1cb7260aaf07001901ce011edb010100001ccd02000ad1279d098601e3bcb9b3a3e74be9bde6b6cd4899b4dce3f31888bc9ef6d116b88dd581d90eb8a492c79709cef3c980dd04e88c8697dd029885bcff9301a883a4cca55287da99d32880e4929516b0d2e48b08809483d107cf97e8ef02c587f8a502af89c8cd01c384e1e375000501cb01cedba91dc6c58f10c481d108d4b1cf049caeb902aea4e76c89a564e1cd1ffdd11ec99513989726000701cb01f49301d5b9689f35951cb7250ad10e001a01cb01cc010006039901d727a3098601e4bce7c6a8b14c94a2c28dbb48c293c8fc85189686c2fed716c4e2af8e8f0ec0b78ecc8109d4aa9498ab04eae7da99ab0299a3c0a2e501a8e28cfba352b681aca52897ade0b316bda3a3ad0884d5f9d707d3be8de902c6bfafa302b0b4cbbb01c3f2e9957c94eea53cf0f5bf1dd79bc910cdabd708d9a389049edfaf02afcfb16cc6a3659abb208fd71ec99513a3810195000701ce01f5e502000601ce01b31cb7250ad706001901ce011ca1010100001bf902000add27a9098601e5bd95d9acfb4cbf879de4a948eaf2b5949718a3d0e786dd16d1b7899ac50ec8ca8ad0eb09d9e0dfaff904edc3ae9af9029ac1c3c6b701a9c0f5aaa152e4a8bef728adf7aed116c9f3e2cf088997efdd07d7e4b2e302c7f6e6a102b1dfcea901c4e0f0c775000501cb01938fd51de7f28310d6d5dd08de94c304a190a502b0f9fb6d83a165d3a920a1dd1ec99513adeb26000701cb01f7b702000601cb01d11cb7250add06001a01cb01f801020000000ae527b1098601e6e8a8c888b34cf88dc2d89149a19bc5b4af18b5dec1e6e516e2a881ab8d0ed3b8dad7a309e0feeea4e104f192f3c7e1029c949da0cf01aabfab93c953a287ad8f28cc8496f916dadf8ca7088f9ab7e507ddc28edb02c9ebafc902b3c3d29101c5f3cfdf7c94eea53dc0dd9d1dfe8ffb10e38de508e4d6bb04a4a6ed02b2ddb36dd4c9669f9120b9e51ec99513bca3019c000701cc01f9cf02000501cc0135f91cb7250ae507001901cc011bc302000503b8010af727c3098601e9e9b38196914df8bbd5dcdb4a9bb889fce518debdadfef71788a68fd0af0eebf1cee5e109f1a2cfebcb04f9a5efcccb029feea78bc501acdbe4a0c35abca29d9d298fe181d318d6a0cde5089ce099f707eab4fdc902ce91d4c302b7c4dadb01c8bde5f50185c282a742e9f7a71eb093a9129cf1ff09c5fee10180000501ec01b6dd916f8bc367c9db20eff71ec99513dce112000601ec0102fec503000501ec0136d31cb7250af707001901ec011ad3010100001a990242060c080418180b0a031818020701050203020314051a9302030000000b8f27db098601edeaebcda8b94fa3cec4b8934bbeb3baddad46b0eae886951994e6be9f8f17baf8f882870f8cbdbef9890998d1d994d104d8cbb1cd9b02a4e6b49a8d0195e0c0f0814eb8d2df9f29ea87bacb15b2adebb708aee7f28f06e592848302d3efb0bb028e8f82890187e799bf43fcd6bf1ef2ed9112c4f4d709dafa8904f4d1bf02bc87b970ffbb69ad9321b88f1ec9951488890c9bd1068ed103858d01d5b96fe737cb1ebf250b8f0a9509bd0983038101e701a5694d372321150f0b070503011319cd010101f0002f0101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,1,true⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1676 0x107008110bf02000ed72b9f09860984a8ccd2e306cffbd1e7af0381b899c6a101e7a1dc90c77991d4ea99378883d3972184e8cbc10b81cdc3eb0abe9a9dd509e7a3beb103bfb3b4c703a2b6bfbb01bfdf96c3728eeeb357000901b001a6d8f503000d01b00194dfc760838d2c93d71ebd9112f6930f000a01b001dc9902000801b001d701001a01b001be01000808dd01000ee12ba90986098abca68bb506d4bda4bbc90383bee283e701e8bfa19bf179e497bfaf37adc4eea1219ba9a8c70b898de2ed0ac5acc7d309edfaccd703c1e497f103a4d3c49d01c0e1e5d572dccce550000901d401b1e6b303000d01d40195c4f160838d2cb1e11ebd911383850f000a01d401ddaf02000801d401e101001a01d401b101010000120d0a28020c070118030101481200050a87011c360e03090a0c02031518190c0d000b038701ed2bb509860991edc4cfb106d9f2baedb50385f9ec9abb01e9fca7a9bd7ac79ad8e337dac6a8ad21b6aa989b0b928e88890acdf5e0b709f5fcddeb03c4d1f5bd03a7a9c9f901c1fec4d173b9f1a14e000901af01bf909708a0a28f07000a01af01bebd60838d2cd5ed1ebd911392c10e000a078601dee302000801af01ed01001a01af01a30100050387019d02000ef32bbb09860995c693f1af06dccd8686ab038797b1a5e501eadaeab0a37af8dca5bd37f18785b321c3ead0850b96ce9ad70ad29aace909f9fde6b503c688e4a303a8d4cce701c2ccf48f73e8c3bf52000901d801c5e58908a0def507000901d80196fba360838d2ce7f31ebd91139a9f0c9cab12000701d801dfbd02000801d801f301001a01d8019c01020000120c03181830230403050110000508dc011b03181305210a03021701100706100201011213000a0780010ef92bc1098609999ee393ad06dfa7d19fa10388b4f6b18f01ebb9adb7897baa9df2973887c7e2b921d1ab87ef0b9b8eada50ad6bef99b09fdfeeeff03c7bfd38903a9ffcfd501c39ba3cd749795dd4f000901a901ccb9fb08a488bf07000901a90197b88960838d2cf9f91ebd9113a1fd0ca1a112000701a901e09702000601a901200ef903001a01a9019501010000108102000f8b2bd3098606e7b7b2ea83038c8dc5d38d01edd4f6cbbb7cbee2d8a538cb89f9cb21f9ecafad0ba8cee58f0ae3acdeb10a8a8288dd03cbe49fbb03ae80d89f01c586b28775a38cb752000901a901e0b8d108ae859d07000901a90198eebb60838d2db08b1ebd9113b9970cb08312000801a901a501000801a9018b01001901a9011080010200000fff02000f8d2bd5098606e8aaf6c7d5038cc287ac9b01edf4b7cddd7ccfa39cc338d2ca98cd21feacc1fb0baa8eeba90ae4e3cd970a8bad8bcb03cca199dd03aeb9d99901c5a0c1f175b2d2c153000901ad01e2d4f708af938b07000901ad019982dd60838d2db68d1ebd9113bbe10cb1d512000701ad01e2c302000801ad018d01001a01ad01fe01000901ad01ed02000f9d2be5098606efc794b4e5038fe694f58b01eff0bfdfed7dd3a7beb3398ecc90dd22a2add6eb0bb68f9cf90af09ac3c734000701ad0188ebed03000601ad01c6f1c0c15ce895c908000901ad01f4b7a708b881fb07000a01ad01a4ed60838d2de69d1ebd9113d0b10e001401ad019d01001a01ad01ec01020000010700810feb02000f9f2be7098606f0bad892b703909ad6ce9901f09080e28f7de3e882d139968cafdf22a6ede9b90bb7cfa3930af1d1b2ad3e000601c201d0c5e68f04000601c201c78bd0ab5cf4ae8308000801c20110f6d3cd08b98fe908000901c2019ab98f60838d2dec9f1ebd9113d2fb0f001201c2011f0f9f03001a01c201ea010200006f0102030230071213290c1305010e000000072b04140410081a2805010323000c01c601b52bfd098601f2eacbfb857f99adf19b39e8cf84f522d8afb6930bc88fe7b10b81acf58f24000601c001d5e4a78504000701c001aafeb95dfabb8107000901c0018f8aef08c5a8a307000a01c001988560838d2eaeb51ebd9113efa90e001201c0011d0fb503001a01c001d301010000010f02010621092f1912060f0201010301021200000005120f1c1c022f01181602010c28000a019b010fbb2c8309867fcaefbdf539ff8fe1fb22e5efedfd0bcccff9ff0b85d1c1c106e2bbfea703d79b95eb02a0e9aa8d01c9f9adf75e9f84af39e1eee91aa0ecc71195dfe108c8d1ed03e08fc102a089a7019cd4eb60838d2ec0bb1ebd9113f7870c9bd1068c9d02e2d301d4e56fbb32d51eb31c0fbb0a9109bd0983038101e701a5694d372321150f0b07050301130fcd0101019100270101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,1,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block49 (.nil))
      28 2009 0x11c702000df72abf098612edf6dc89ed08c99ed8b38306a4d29ed8cf02eddfc8918101dbb9aba3e772f9bb9ef9349ff882b71face1cea10ab9cb9a8b09f9d0d7b509a792b59103a8c5c7e7038d8691db01b5f99ee373e4b6bf59000901de01c59a8903000e01de0192e760838d29f2f708001a01de01f701001a01de010510a90105131e260501260e03090c010c000000060e051818220209020116022402030601011223000a04e0010dfb2ac3098612f3abf2bbd908cbd9e2c9d706a6b9a693f302eec8cbc39d01dbf8ada8ab739abca7b534aef8c0bb1fb5e1f3bd0abccba6bf09fcbeb58109a9e8baed03a9bfbcab038df893cf01b6adbeb77485d6a355000901cd01c9fa8503000e01cd01bbab60838d29fefb08001a01cd01fb01001a01cd01bf010100000501020514180c023a410106111f180115000803940111bd02000dfd2ac5098612f686bdd4cf08ccf7a7d58106a7ace9f1c502eefd8d9cab01dc97eeaacd73aafcebd334b6b8dfbd1fbaa2868b0abe8bacd909fdf5a3e709ab93bddb03a9fcb6cd038eb194c901b6c7cea17496a69559000901b501ccaa02000e0cfe018dcfcd60838d2a84fd09001901b5010dfd02001a01b501bc0100050cfe01ab02000e892ad109861386a680ea9308d4a8c698fd06ace280a3b102f1b897b2ff01ddd4f4b899748e80858734e3ba99c91fd5a2f5df0ac78bd1f50a86bebccb09b395ceef03acea94990391879aa501b7e4ad9d74fa85c158000901de01dac9f703000d01de018ec99960838d2aa98909001a01de018901001a01de01aa0100050a94010f0517191830110101090c080c00050bc90106011009100701185a170613061815041011000a0ce9010e932adb09861393eaf8e6e108dabc9fd1cf06b1a3d2f7cb02f3bedff0c501def2b9c3c374e0c2da9d3588fbb4d31febe3d2e50acecbf0f70a8dd0e6c909b9ecdd9503af9af7c30393a49f8701b8e6fcaf75cd94fb5500090bb001e6b9ed03000d01b2018faec360838d2ac7931ebd9112a40e000b078101d40100090781019301001a01af019b01000605cf019f2ae7098613a48abbfca508e1edbe95cb06b6d8e9a9b702f5f9ea879901e0afbfd18f75c3c5f3d135b5fceedf2086e4c2b90ad7cc96930a9699ffad09c1eeeea903b288d58f0395faa4e301ba83dbab6edbc49b39ff97c51aa0ecc70fe8c0cd60000e01b201a88f55c1b72aeb9f12adfb0c9bd1068fa902e2d301d5d11700080a81019f01001901b501118902000505d201ff02000ea72aef098613aef4e8dffd08e6e3d2c2f306baa6f89fff02f7cbf0ebd101e1adc3da977685c884c935d3fdeae72098e58cf10addccaefb0a9bf5bac509c79af9e103b3fcbe970397dea8cb01baec9ad36f99dcc33a9fe19d5c000501b901fe99d903000d01b90190f99760838d2b83a71ebd9112b8a30c9bd10692e102e2d301d6c91b000801b901a701001a01b901fe010200000107008110e902000eb72aff098613c4c9c2a7ad08f0cffb9dc306c1c3968d8f02faeffeb4c101e3a9cbeca77789cca6b9368fffe2f720bce6a1e10ae9cce0cb0aa7acb0f509d1f390d103b7e490a7039ba6b09b01bcbd99a370968d933ae0f4cd66000501b20183949503000d01b201929ba760838d2bb3b71ebd9112ccf30c9bd10699d102e2d301d8b91b000801b201b701001a01b201e80100050793010ec52b8d098613d7c3d0d5e708f99edeece906c7ebf09ccd02fddfcaa4a301e58692fc9577fd90848b36c4c1bc8520dca7a4830af48d8c810ab1acb8bf09dba0a4d303bb8ee895039eb5b6f101bdf488897182f7d93b99f5c759000501b20192da9f03000e01b201a99560838d2bddc51ebd9112def90e000b01b2018b01000801b201c501001a01b201d501010000000ecb2b93098613dfd3b2a0c908fcf7ae8ee706cac6bbb5c302fefd8fafcd01e5e4d682fb78aed1d0e536db82998b20e9e7dbed0af8cd9ecf0ab5d184f109dfa1ad9d03bcc5d6fb039fe0b9df01bec2b7c771b1c9f73bb2ac5e000604af0199af9103000d01b50193e5fb60838d2befcb1ebd9112e6d70f000a01b501dae502000801b501cb01001a01b501cd0101000010c902000ecf2b97098613e588c8d2b508ffb2b8a5bb06ccadc2f0e702ffe692e1e901e6a3d887bf78cfd2d9a136ea82d78f20f2e881890afbcdab830ab8bee2bd09e1f7b2f903bdbfcbbf03a0d2bbd301bef6d79b71d0d68b3bc2d1d562000501b5019de7dd03000e01b5018ebf60838d2bfbcf1ebd9112ebeb0e000b01b501a101000801b501cf01001a01b501c80102000010c702000ed12b99098613e7e393ebab0980cffdb0e506cda186ceb903809ad4baf701e6c39989e178e0939dbf36f1c2f69120f7a893d70afd8db19d0ab9f5d1a309e3a2b5e703bdfcc5e103a18bbccd01bf90e78571e09c953bcae48b62000501c501a0848303000e01c501a2e160838d2c81d11ebd9112eeb50e000b01c501bf01000601c501210ed103001a01c501c6010200001101013611010a0b0327081009010e14000701b40110c102000ed52b9d098609838b87c7b906cf888e89dd038183d7ed9301e7829b8ea5798194a5fb3780c3b4952180a8b8f30b808dbdd10abce3aeef09e5f8bbc303bef6baa503a1fdbec101bfc586d971ffa8a939e1eee91aa0ecc710a4bccf08a0a28f03e08fc102a089a70194cba560838d2c8dd51ebd9112f3c90c9bd1068c9d02e2d301dbfb6fbb32d51eb3200ed50a9109bd0983038101e701a5694d372321150f0b070503011310c0010201ad00310101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block50 (.nil))
      31 2361 0xcf929c109861d9af3c282a511c3abdae7e307fbd9d7e9ad05ebe3f3cda102d3f39da38f01cbf8ab95896ae9d9d49730c7a8e0b91d9198b9ef09db8893a5099fd0939b08d2fc80ff038ac5b18902f0fed5d501ddb2b3b36bcd8db15c000501b801d0abf503001201b801968955c1b726f7f917aeaf0b000701b801ab9902000b01b801f901001a01b801b30101000013a702000cff29c709861da8b8b9fef311cbbbbcb2c507ffb2a78bab05eebebee69702d590e2aeb901ccd6ee9bef6b9b9ba0f130dde9bdbf1d9ed8f1d909dfc8a5f309a3f4dfcd08d6fd89c9038bfc9fef02f2a9d8c301de9981f56bfefd8764000501b501df80a303001201b501d2ef55c1b72789ff17b9990b000701b501acdf02000a01b5010cff02001a01b501a60100060aa2018329cb09861db1bbdfa7a711d0f0d2e4b10881edb1a1ff05f0a5c6a1bb02d5f9e5e0d501cd95f0a0b36bbc9ca9ad30ece9fbc31da7d996f509e2c8b2a709a6e2bd9908d9d38fa5038cf694b302f39bdab701deddb6a16ca09ceb5a000501b901e8e39703001101b90183fbb355c1b727968317c0b50c000701b901ade302000b01b9018301001a01b9019d01000a05fc018529cd09861db5fdb1fbc111d3cb9dfda708838af6ada905f19989ff8d02d6aea7b9e301cdb5b1a2d56bccdcedcb30f4aa9ac51dac99a9c309e488b8c109a899abff08dafe9293038db38ed502f3d4dbb101deffd0b76cb0ecdd39e1eee91fedd4d162001101b501848fd555c1b7279c8517c4830c000701b501aea502000b01b5018501001901b5011399020006038e019d29e509861dec9191edf911f48aa4a8af0891edb3b5a105fc83b6e2e502dba4bbe78b01d0afbdbded6d92e3a0b331cead8edd1de29b88eb09f68982f909b9abddc708eb82b4bb03938ec9ed02f980e6e901e29a8abf6df8abb55a000501d901a8a68903001201d90182ed55c1b727e49d17efab0b000701d901b4bd02000b01d9019d01001a01d901e70101000003181d67150c181d041002010c000000090c2f06191325100f0a0a20000a0fec010da129e909861df594b796ad11f9bfbada9b0894a8bdcbf505fdeabe9e8902dc8dbf99a701d0eebfc2b16db3e4a8ef31ddadcce11deb9bae8709f9898fad09bc99bb9308edd8ba97039488beb102f9f2e8dd01e2debeeb6e99cb9939e1eee920b288fd0fe0c19167000e01b501abb155c1b727f0a117f6c70b000701b501b5c102000b01b501a101001a01b501df0100060cfe01a329eb09861df9d689eac711fc9a85f3910895c682d79f05fede81fbdb02dcc280f2b501d18e80c4d36dc4a4ed8d31e4edebe31defdbc0d509fac995c709bdd0a9f908ef83bd850394c5b8d302faabe9d701e380d9816eaa9b8b39e5acd520b6fab70fe1badd66000d01b90186bfd355c1b727f6a317fa950c000601b90103b68303000b01b901a301001a01b901db01000a08d101ad29f509861e909ea78fc91289defdefdf089bd9dc8ff106839fd4cff502dec8c9affb01d2abc5cffd6e96e7c2a3328aaf86ed1e869c9ddb0a8289b4c909c4e2d3f708f5dacbab0396f69bfd02fcc8eeb901aeb2d5916efdaac53a90f1db5e000501b801edaad303000d01b80187a4fd55c1b72894ad188c9b0c001401b801ad01001a01b801c701000502ed01b102000db92a8109861eaba89788e51299fec185a308a38afad3ed0688d4eb81e102e183d3c6cf01d3e8cbddc96ef9eadbd732b7b0c0f91ea19d8daf0a8b89d9e509cdabecdb08fddcdcbf0399e3f9c902ff9ef49501afcfb48d6fe189f13ac591af62000501b501fbcac703000e01b5019ec955c1b728b8b918a1ef0b001401b501b901001a01b501b001000604a801bb2a8309861eafe9e9dcff129cd98c9e9908a4a8bfdf970689c8aedfb302e1b8959fdd01d4888cdfeb6f8aab9ff532bef0dffb1ea5dd9ffd0a8cc9dfff09cee2dbc108ff87dfad039aa0f3eb02ffd7f58f01afe9c3f76ff1d9e33acdebfd1aa0ecc70ffdfac566000d01b80188b2eb55c1b728bebb18a5bd0c001401b801bb01001a01b801ad01010000129b02000dc52a8d09861ec6b287828112aa9e849ae708aabc9997e9068e8a81b3cd02e3bedddda301d5a5d1eb956fdcedf58b32e4b1fb851ebc9dfd830a9489ff8109d5f585bf0985deedd3039cd1d7950381f4f9f101b0ec938970c4e99d3af9b18368000501b80189eabb03000e01b801989555c1b728dcc518b7c30b0014079d01c501001a01bb019a01020000128d02000dcd2a9509861ed8b8d1d2e912b588b0febf08afb2adc5910691d890aa9502e590e4c1db01d6a3d5f49d709ef086833382b2f78d1ece9ec7bb0a9a8a97e909dbd0c0d7098b8af98b039ec5c09d0383d8fdd901b1d4d2b17187a8e53b9c9bbb68000501b80193aab303000d01b80189e99d60838d28f4cd09001a01b801cd01001a01b8018c01020000000dd32a9b09861ee5fdc9cfb712bd9892c9a108b38afce78f0694b2dbc38b02e6aea9cd8501d78298fb8370d0b1d2dd3398f3d4931edbdeffa50a9ecaaab709dff58d89098f8c81d5039ffcaf8303858480c701b2a381ef71b998bb3bb6aba565000501bc019abaad03000e01bc01a68360838d2986d308001a01bc01d301001901bc01128102000a01bc01d92aa109861ef3c2c1cc8512c5a7f4948308b6e3cc898d06978da6dc8102e7cbeed8af01d7e0dc81e97181f39fb733afb4b1991ee99fb78f0aa38abd8509e499d9bb09938d8a9f03a1b39de90386af83b501b2f1b1ad71eb88915a000901bc01a1caa703000d01bc018ae2e960838d2998d909001a01bc01d901001a01bc01f70101000001070081000ddf2aa709861f8187b9c8d312cdb7d5dee508babc9bab8b0699e7f1f4f702e8e9b3e3d901d8bf9f88cf71b3b4ec9133c5f58e9f1ef6dfeef90aa7cacfd309e8bea5ed09978e92e903a2ea8ccf0387da86a301b3bfe0eb729cf7e765000901b201a8daa103000d01b2018b9fcf60838d29aadf09001801b201220ddf03001a01b201ed01000501b2010df12ab9098612e5e6fabf8b08c5c689918506a1f7d3bfd902ecc28385d701dadae89d8172c7f9d29f3489b7a5b11f9fa196b70ab58b87bd09f5ac8b8309a391acc703a78ed981038bdb8eed01b5aaefa573b2c6e939e1eee91aa0ecc710be8a8f08a0a28f03e08fc102a089a7018cd68160838d29e0f11ebd9112a4d70c9bd1068c9d02e2d301d4e56fbb32d51eb3210df10a9109bd0983038101e701a5694d372321150f0b070503011311cf010101af003b0101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block51 (.nil))
      24 1878 0x80b02150617240c310c070101040e000901d201fb02000cab28f309861beaf3aaaeaf10d9dee69be90bf6fac981cb07cbd9d1afc705c8caa289a302c3f39b8fed01c2abc3bcdb65e684ef852ea2dfa6eb1be1d2e48d09a0c6a1af08e7f4b2914c000601d201f7fc90db04000601d201a190d0a704000901d201c0f9f70a85f6b507000501d201dedabd7cffdb6fa881258dab1ebd9116a1cd12000701d201afe102000601d201d71eb3220cab06001a01d201050df101140a11070f390412190308040a010e000801d20114ef02000caf28f709861bf3f6cfd6e310df93fccdd50bfae9d980cf07ce94dbc69b05cab1a9c4c702c4dc9ec28901c2eac5c19f668785f7c12eb1dfe4ef1bead389a909a3c6ade308eae28fdd4d000601d101f8f6859f04000601d1019789dedf04000901d101c7cd8b0a8997b107000501d101dfcc997da89f6fcc8d2599af1ebd9116a8e912000701d101b001000607fa013deb1eb3220caf07001a01d101ee0102000003211404081015031206181511000e01e101bd298509861c93c292a49910f28e8afc8f0c88aed0fd9d07d6e3bf95c105d0da83d48502c7cbeab1eb01c4c78cd18d66fac9d5932ee6a1bdfd1c8a948bcb09ae86d99908f4e297a706e2bbfea702fca0dd8d02a0e9aa8d0198b4e1cd4ee2c5d529a1aacb14def0910a94cae305a095db02e2da9b7eb68d70cab725c3bd1ebd9116c28b0183000701e501b4d702000501e5013eb11eb3220cbd07001a01e501c7010100000f3d18250712060213020110000504df01120318305a110a03032d031201030e0f000b04cd01c1298909861c9cc5b7cccd10f7c3a1adfb0c8c9de0fca107d99ec9ac9505d2c18b8fa902c8b4ede48701c5868ed5d1679bcaddcf2ef5a1fc811c9394b0e709b186e5cd08f7cff4f308adc7b0f702fd9ad1d102e4c2bafd01e4dce4975c000901bd01d6b2f103000901bd01f9d99502a089a77eded170eec325cfc11ebd9116c9a716000701bd019ce102000b01bd01c101001a01bd01bd01000601bd01c7298f09861caa8aafc99b10ffd382f8dd0c9284b8fae707dcf798ce9305d59bd6a89f02c9d2b2efb101c5e4d1dcb767cd8caaa92f8be2d9871ca0d4e8d109b5c6f89b08fbf4c1a508b1c8b9c102fed1c0b702e5edbdeb01e5cac0a15c000901bd01e6899703000a01bd01899302000501bd019bb771a4d525e1c71ebd9116d4910e000801bd01a701000b01bd01c701001a01bd01ad01010000000cc9299109861caecc829db51182adce91d30c93fc80faa907de94ddd9bd05d68f9a85f102ca86f4c8bf01c68492ded967ddcceec72f93a2f8891ca594fb9f09b786feb508fdabb08b08b2f3bcaf02ff8ebad902e6a6bee501e5ef89cf7be3ffe139e1eee920eba56e000901cd0104fceebd04000501cd01afd971b6db25e7c91ebd9116d7df0e000701ca019ee902000901ca01230cc903001a01ca01a7010100001e0a141d050e1301102418010c12000a07b0010ccd299509861cb7cfa7c5e91187e2e4c3bf07e0cfe7f09105d7f6a1c19502caeff7fadb01c6c394e39d67fecdf7832fa2a3b68d1cae95a0bb09ba878ae90980998dd708b5c9c28b038088af9d02e798c0d901d7c1f3cf68dfafe55b000501b701e4ebf903001001b7017fd89d55c1b725f3cd16defb0c000701b8019fed02000b01b801cd01001a01b8019d01010000148f02000cd3299b09861cc5949fc2b7118ff2c68ea107e4a8b7928f05dad0ecda8b02cc8dbd868501c7a1d7ea8368b08fc3dd2fb8e493931cbbd5d8a509bec79db70984bdda8908b9cacad50381bf9e8302e8c3c3c701d8a8c29169919fbb64000501b501f3c0a703001201b501958355c1b72685d316e9e50b000801b501b301000b01b501d301001a01b5018e01000504bd010cd5299d09861cc9d5f296d11192cd91a79707e5c5fc9db905dbc4b0b7dd02ccc1fedf9301c7c198eca568c0d087fb2fc0a4b2951cc095eaf309c087a3d10985f4c8ef08baf5cdc30381fc98a502e8fcc4c101d8cadca769a1efad39e1eee91ef8b1e163001201b801a9a555c1b7268bd516edb30b000701b801a1f502000b01b801d501001901b80114890101000013fb02000cdb29a309861cd79aea939f119adcf2f1f907e99ecbbfb705de9efbd0d302cddfc3eabd01c89fdbf38b68f291d4d52fd6e58f9b1ccdd6a2dd09c4c7b69f098a9995a108bef6d68d0383b3878b02eaa7c7af01d9b1aae969d3df8365000501d00187868f03001101d00180e68b55c1b7269ddb16f89d0c000701d001a3bb02000b01d001db01001a01d001fa01020000070c051a17011d0c0713030d0c0118011016000701bd0113e302000ce529ad09861cede387b8a111a8a1eaeec707efb2a4f88905e2e0cea4ed02cfe68ca88301c9bda0feb569c4d4a9eb2ffca6aaa51ce496ffe309cc87d5a10991abbf9f08c5cde4b30385e3eab502ecc4cc9101dadcadd76aa6eebd39e1eee91f9fbdb10fe0c19108a0a28f03e08fc102a089a70181cbb555c1b726bbe5178aa30c9bd1068c9d03a68501d4e56fbb32d51eb3210ce50a9109bd0983038101e701a5694d372321150f0b070503011313e2010201b600290101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block52 (.nil))
      28 2266 0x17ad02000bd1289909861a9fe9a2e19d0fdff2aebaab0b9ff6a197b10794a8acb1e5059ffbba93b903dffce0b2bb02b1b88ee5f7029ffe86d1bd01b7a1d5d6e10182f3bd99b35fffacf0bf3d8b9cc7cb2bd194b3911a978c9ed708dd848a9d08a7cfb8a307e2de90e702e2c592e102cbca85cd01d4dcd88778000501f301a8b4a9209dc7c3128b82d109bcd0cf04cdaee502cadbe775efe16e9ecd22fed11ebd9114ff9726000701f301979302000601f301951eb3270bd106001a01f301ac010bdb02050402020101010903040b120804030201140d1114050bd502050000179d02000bd5289d09861aa8ecc889d10fe5a7c4ec970ba3e5b196b50796e3b6c8b905a1e2c1cedd03e1a1e5dce702b2a192989302a0e189eaf101b7e0d7dba50183a0bed3bf60a0adf8fb3da09d9eb72be094f1951aa08cc3f308e08496d108aabd95ef07e5b496c302e3bf87a502ccbc87c101d5a5eae37be3ffe142bf9b8d20a8d28f12919ed509bff1cb04cef9b902cbcdc37698a56ec4c1238ad51ebd911586b301c4000701cf01989f02000601cf01a91eb3270bd506001a01cf019c010005039701070081000bdb28a309861ab6b1c0869f0fedb7a6b6f90ba9cc8994fb079abc85eab705a4bd8ce7d303e399addca902b3bed7a3bd02a1f5ced0ff01b8bf9ae28b0183e480ead160d1efc5d52bf6d5ce9b1aadccfbdd08e4c4a99f08aee1e2a102e4f5f68b02cde78aaf01d693c6ed018f87cdcb47b197cf20b9a28113bbfae70a99a7f90183000501c801ccf88d76d58b6efdaf239cdb1ebd9115919d12000701c80199f102000501c8013ac71eb3250bdb07001901c80117850101000016d902000be728af09861ad1bbafffbb0ffdd6e9ccbd0bb599b9928707a1eda4aeb305a9f2a399bf03e788bddbad02b5f9e1ba9102a49ed89d9b01b9fca0efd761b4f2df892ca3d788a71ac8cdebb108edc4cebb08b7aafb855f000601da01e7e3d3d704000601da01909a999747faaaab20dac1e513cff4a30aa3e1bd14000501da01cfcda177ced76fef8b23c0e71ebd9115a6f112000701da019d9502000601da01831eb3240be706001a01da01d801020000011a030c110c07090f181a060e0113000b01da01ad02000bf328bb09861aecc59ff8d7108df6ace2810bc0e6e98f9307a99ec2f2af05afa7b9cbab03eaf7cddab102b8b4ebd0e501bbb9a6fda36297f5f8bd2cd0d8c2b31ae3cedb8508f6c4f3d708bff493e952000601da01ead1b1a304000601da0191ace4e348c3bd8720fbe1c913e3eddf0aae9b8114000501da01d2a2b578c8a370e0e723e4f31ebd9115bcc512000701da01a0b902000601da01bf1eb3230bf306001a01da01ac01000501da0103210d06141005023103090803010e000909bf01169102000bfb28c309861afecbeac9bf1098e0d9c5d90bc8c5898d9b07ae94d79fd705b2f5c8c1f303edc1d8af8902ba86f2b59d01bcb7ab86ab62d9f889b52ceed9bebb1af5cfa5bd08fcc58cbf08c5cfcf8153000601bc01ecc59aab04000601bc01928ec1eb48f49eef2191f6e113f194870ab596d914000501bc01d485ed7999ab6bf6f123fcfb1ebd9115cafd12000701bc01a2d102000501bc013be71eb3230bfb07001901bc0116900102000015e902000c8728cf09861b99d5dac2db10a9809cdb9d0bd492b98aa707b5c5f5e3d305b8aadef3df02bcc1fccbf101bdf4b193f763bcfba2e92d9bdaf8c71b90d095910985c5b1db08ce98e7e553000601b901efb2f7f704000601b90193a18db749bdb1cb21b396c514858dc30abfd09d14000501b901d6db817a92f76ce39524a1871ebd9115e0d112000701b901a5f502000601b901a31eb3220c8706001a01b901e801020000000c8d28d509861ba79ad2bfa910b18ffea5ff0bd9f99188ed07b99ec585d105bb85aa8cd502bddfc1d79b01bed2f49add63eebcefc32db29bd5cd1b9e90ccfb098a85c4a908d2bdb4974f000601bc01f0e9e6dd04000701bc0188e2f103000901bc018f8aa10ac4ecff07000601bc0185cb7acfdd6d99a724b38d1ebd9115ebbb11000701bc01a7c702000601bc01c11eb3220c8d06001a01bc01d50101000015c902000c9128d909861bb09df7e7dd10b6c594d7eb0bdde8a187f107bbd9cf9ca505bcecb1c7f902bec8c589b701bf91f69fa1648fbdf7ff2dc19c93d11ba790f297098d85d0dd08d5ab91e352000601e301f1e3dba104000601e3019ebd82c504000901e30195ddb50ac8aaeb07000501e301d8f7a77af8a16dbdb324bf911ebd9115f2d712000701e301a8d302000601e301d51eb3220c9106001a01e301c80102000014042506010e1f020b0d01180d090102100000001b0401042b3508091e1602020c26000b01d1019728df09861bbde2efe4ab10bed4f6a2cd0be3cef986b707bfb29ebea305bfc6fce0ef02bfe68a94e101bff0b9a68764c0ffc4d92dd7dcf0d71bb4d1aa810991c5e3ab08d9cfde9548000601d101f39aca8704000701d1018bb28303000901d1019fda930acdc7cd07000501d101daa1f17bb5876df3c524d1971ebd9115fdc112000701d101aaa502000501d1013cf31eb3220c9707001a01d101b50101000011100813170d1d0715031e0f03010e14000b01d3019f28e709861bcfe9bab59310c9bfa386a50bebad9984bf07c4a8b2ebcb05c3958bd7b702c1b890f99901c0eebdaf8f658381d5d12df5ddecdf1bc6d1f4b90997c5fc9308dfab99ad48000601d301f58eb38f04000601d3019ff3f1ab04000901d301ad80bb0ad4c3a507000601d30185a97c868f6ebbdd24e99f1ebd91168bf911000701d301acbd02000601d3019b1eb3220c9f06001a01d3019d01010000070f1c1810080e0406181602120105011016000a01c0010ca328eb09861bd8ecdfddc710cef4b9b8910bef9ca983c307c6e3bd829f05c4fc9392db02c2a194abb501c1adbfb3d365a482de8d2e84deaae31bcfd299d5099ac688c708e298f6f906e2bbfea702f688a7d302a0e9aa8d01a0a890ff4ee2c5d529a1aacb14b3d3cf0ad8819105a095db02dcf7857caed36edfe924f5a31ebd911693950c9bd1068c9d03adc901d4e56fbb3daf1eb3220ca30a9109bd0983038101e701a5694d372321150f0b07050301131591010101b6002f0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block53 (.nil))
      26 3690 0x19cb0200040006028b011993f6a0aef70f8bfa93b5e10ae3fbe9a6b306ee94ced2cf18000601f30103cbfecde29106000601ed010293ff9587d706000601e7017db9e6d4f905000501e2013ac5d285c105001901dd010506b0010a01d8010506b0010501d30101bed4f1d105000606b00191cf9daf01889888837be3ffe15cd5a9fb11003901bb012e0b9303001a038e01ca010d010304080b1d03090303110d0b0601010112054bbbe2e18ce50b9327db09860583fe86bccb02a4dc9a9bc501afd0f690c35bffdcad9d29e8ccf1d3198bc7dde508aec2c9f707fbaacdc907b9a8b89502d3e3c4c302bde2e88701cbeef5f561000501d301c6fb9b1ef1e3a911aad093098a91cd04b4e9cf02bcf99570fbc369d38721c4931ebd91148fa526000801d3019901000601d301df1eb31f0b9306001a02fd01e501000509ec010601d8011998b7f383910f8ed4deced70ae5f3b1a5f506efb293ddf918000601c00103ccd190b7a706000601ba010294b0d6d4b106000601b4017dd0a7b1ff05000501af013ad092b0f705006501aa01270b9503001a03b201bf010ce5024bc9a7d989b30b9527dd09860584f1ca9a9d02a590dbf4d301aff0b792e55c909cf1bb29f08d90d5199087f0b308b082d09107fce1bcaf07bad3bb8302d4a0bee502be9be98101cc93bfa350000503c101d2aecd1ef7a8cf11adde95098be28b04b5cef902bdb283718fe569e68121ca951ebd911492f326000702880186df020006028801e91eb31f0b9506001a03c101df0103000019ab020009000602990119a1bb98abc50f9489f580c30ae9e2c1a4f906f1ed9df4cd18000602810103cdf695e1d306000601fb01029593d9ede506000601f5017dfda8ec8b05000501f0013ae59387e305001901eb010503c5010a01e6010503c5010501e10101bfbbc09305000703c5019dcced0188e1ade908000503c5018799d15783e2fd4ee2c5d5449ef0d53fe995b139e1eee917003501b901320b9903001a03bd01aa010d04060112020c18010501111206080110054be4b1c982cf0b9927e109860586d8d1d5c102a5f9dfa6ef01b0afb997a95cb19df9f729ff8dced919998895cf08b382dcc507ffcf99fb07bda9c0df02d59ab3a902bf8deaf501ccdcd15e00051ced013fe995b11f82b39b11b3fa99098f838704b799cd02bea3df71b8a96a8bf521d6991ebd91149a8f27000702840187eb02000502840137fd1eb31f0b9907001a03ae01d501040300060cc901198d020004000602820119af8090a8930f9c99d6cba50aefc999a3bf06f5c5ed96cb18000601ea0103cfeddde19506000601e4010296a89ed3f306000601de017ec0eb839d05000501d9013b84d48a8505001901d4010506a7010a01cf010506a7010501ca0101c0a28ed50500060ccb0192ebfcab0189aad308000515fa015db989a757b2b59b4ee2c5d50c003901aa013001001b01aa01198c010cc7024c8d80b0f8b90b9f27e709860589b39ceeb702a797a4b29901b18dfc9e8f5ce2dfc6d12a95ceabdf19a6c8cdb908b7c2ef930883f3e6ad07c1aac9a902d6d1a28f02c0b8ede301cdcaae8951000501d3018bafc71f93838d11bda49f0993f4c104b9c9cb02bfcea971f58f6ac4e321e89f1ebd9114a4f926000701d30189bd02000601d3019b1eb31f0b9f06001a02fd01c6010005068c010601d80119c186daf8fb0fa78483aefd0af7a7b9a1c706fabc81c3f318000601c00103d2b7e8b5ed06000601ba010297eea586db06000601b4017f9aedf7b505000501af013baed5b7dd05006501aa01270ba703001a038f01e5010cbd024cc39490eaf10ba727ef0986058d81abe4ff02a8e9ab96d101b28c80a7975da4e1d7c92ab3cfa7e719b8c997f108bdc387fb0889cfa1c507c6d6d4e102d8c58b9702c29cf1cb01cedcd3c150000501e501b8fd8f1fa998a511c9dca7099ab6b904bcdef302c1b1e172c6976b90cb2280a71ebd9114b3b126000701e5018bd502000601e501c31eb31f0ba706001a038f01b20103000018d3020009000601e70119ca8a80a1af0facb999e0e90afb96c9a0cb06fcf78bdac718000601cf0103d3dcede09906000601c9010298d1a8a08f06000601c3017fc7efb1c105000501be013bc3d68ec905001901b9010506a4010a01b4010506a4010501af0101c1efabd905003d01aa012a0bab03001a02fd01d201000502fd01de9e80e48d0bab27f30986058ee8b3a0a302a9d2aec8ed01b2cb82abdb5dc5e2e0852ac2cfe5eb19c1c9bd8d08c0c394af088cbcff9107c9acdabd02d9beffdb02c38ef3bf01cfa5e69d4a000501d301cfe3f31fb4a2f111cff8ab099dd7b504bea9c702c2a3bd72eedb6bb6bf228cab1ebd9114bacd26000701d3018ce102000601d301d71eb31f0bab06001a02fd01a901000514d1010601d80119cecbd2f5c90faf93e4f9df0afd8e91a08d06fe94d0e5f118000601c00103d4afb0b5af06000601ba01029982e9ece906000601b4017fdeb08ec705000501af013bce96b9ff05006501aa01270bad03001a03d601c9010cab024cebe2f8e0db0bad27f50986058fdbf6fdf502aa86f0a1fb01b2eac3adfd5dd6a3a4a32aca9084ed19c689cfdb08c2839ac9088df3edf707cad7ddab02d9fbf9fd02c3c7f4b901cfcaafcb50000503d001db97a51fb9e89711d386ad099fa7f304bf8ef102c2dcab7382fd6bc9b92292ad1ebd9114be9b26000702ac018da702000602ac01e11eb31f0bad06001a03d001a401000503d0011d1d291c030e0a021004030c0c000509010107008104000503cb010602970119dc90caf2970fb7a3c6c4c10b82f4e99ed30781eda087ef0592b6c296eb03d6a6f8b4f124000601f301029a97aed2f706000601ed010180a1f2a5d906000501e7013bedd7bca105001901e2010503d0010a01dd010503d0010501d80101c2f894b105000603d00194f19acf018b9efca37be3ffe15edfa89b58cdf1ff4ee2c5d545bdaec740fdb1bb39e1eee931d0b3c52eb4fee129a1aacb31003501a4013501001b01a40118ad010c97024d94b1e0d6c50bb327fb098602aba4b5ada501b3c986b4e35e87e4f0fd2ae0d0e1f319d3ca87c508c6c3ad97089298baa907ced8e5f502dbb2e8e302c4f2f7a701d0b88bd57be3ffe140fdb1bb1fcab88911dcb0b309a499ad04c1beef02c486f573bfe36c82a722a4b31ebd9114c98576000702ec018ef902000502ec0138ff1eb31e0bb307001902ec010c9601030000020214040512010e09011304191818011017000a049f010602ea0119f79abaebb30fc7c389da850b8ec2999bdf07899ebecbeb0597ebd8c8d703da9688b3f502addfbfc3f9029cc0b89f9330000602ba010181a8f6d3fd06000502b4013cacd9c0e505001902af0105049f010a02aa0105049f010502a50101c4c5b1b5050006049f01968df9cb018cb1c7ef7be3ffe15fc387c759ab96bb150005049f0186c1a341c1e5e7070005049f0184d3992ee5eda529a1aacb1febd7ed1e82e58f1de3dce91c89f4e31aa0ecc718e0e6ad138db4db11ef84bf0fe0c1910dd2dcc10ce1ccad0ba0aec30a80f78509adfca108a0a28f06af91c905faac9505a095db04c69eeb04a0c48f5b002501b101450bbf03001a03e701f701010204040101040c010f010c4308020601101d0414054de5cfb0c2990bbf2887098601b5868cc2af5eeae88ab12b8dd29bff19eecaf79908cfc3d2b3089ae1d38d07d6daf78902dea0c6af02c7c8fd8301d293c3e957000503ce01c1e5e71febd7ed11ef84bf09adfca104c69eeb02c6dc8974b9af6cf48322c8bf1ebd9114ded926000702b601929d02000602b601bb1eb31d0bbf06001a03ce01fb01030000060d05180217012c041105021305020c0a011218000a09d20106029f011a8de2d890b50fd58881d6d30b98988199a9078fb29884bd059cadab9cf103ddb2d5dde302afe68881bf029eb8809ed501b6a3d1cdd9018299baa59b3c000501e3013ce19b99f305001901de010506bb010a01d9010506bb010501d40101c5f0b4a305000706bb0190c8dd018dabdc9908000506bb0196978159f8f4ed07000506bb01c3bbc541fae6e139e1eee932b0989f2f8ec9b329a1aacb2087b2ab1e9cf4f91dfdd1cf230031019801370bc903001a02ec01cd01000502ec01a9a888b19f0bc9289109865fbdaadfc72bb393b7891a858bd49f08d783f1b508a1f3fd8b07ddb285af02e0d1a9d902c9e681e501d3cab2cf7be3ffe141fae6e12087b2ab11fecac909b68ed704ca99bd02c8f8af759ed96dd2e522e6c91ebd9114f0df63000701d40194fb02000601d401ed1eb31c0bc906001a02ec01e6010300000006000601d9011a92a4aae4cf0fd7e2ccefc90b9a8fc998eb0790cfdd8fe7059da0eefac303de8598b2f902b09ac9dacd029ee9c1ebaf01b6c392cffb0182affb82a13c0005019d013cebdbc5a9050065019801270bcb03001a03b701c5010be7024eb6ed80aded0bcb289309865fcdeba3e52bbad3d68b1a89cbe6ed08d8c3f7cf08a3aaebf107dedd889d02e18ea3fb02ca9f82df01d3eefbfd3e000503ad01869a93208cf7d11281d8cb09b7df9504cafee702c9b19d75b2fb6de5df22eccb1ebd9114f4ad260007029f0195c1020005029f0139f71eb31c0bcb07001a03ad01e201030000050319051201040c0811070c0b01181910160009039a0117b502000400070287019ba7d08d830fdd97e3a1b50b9dfed997ef07938ae7a6bb059f87f6b5e703dfaa9ddda502b183cd8ce9029fccc584e301b78294d4bf0182dcfcbcad5feeecaca13d80dc9c952bc9d4948f4a001401bc0106e2bbfea705000a01b70102a0e9aa8d05000501b20101c6d782e501ada5ccbb0197def89b018df581ff7be3ffe160c886d75aa7c78b4ee2c5d546e884f3280039018e013101001b018e0117b4010bdb024ed1f6f0a7890bcf289709861a92cc8c8908dbc4848308a698c9bd07e1b38df902e28898bf02cb9184d301d4b88ed97be3ffe1429d80f72098829d1287f4cf09bb809104ccc9bb02caa2f975dbbf6e8bd322f8cf1ebd9114fbc90c9bd1068c9d0396cd01d4e56fbb3a8b1eb31a0bcf0a9109bd0983038101e701a5694d372321150f0b07050301130bda01040192002b0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,1,true⟩],1319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block54 (.nil))
      23 2898 0x1fbf020004000601ec0117a09db0ebfb06000601e60109fbc3b9c0c706000c01e00103a996bdeaed06000701da01ff8dbed9db05000601d40173fabfb4b505000501cf01368ebfdcdd05001401ca0106f1959de105000506d6010a01c0010506d6010501bb0101b09decad05000506d6013d01b1012b0aa703001a03be01be010fe10245e0d892c3f10aa726ef09860df9deb6f3fd06abd9bbeef304d39fbcfbff028ec8becfd101a2abbf96975584bfc8c926d3bfe6e71798bff0f107ddbffafb07ae97eec502ba87fa9702a5dcb4cb01bcb7fcc1570005028d01e7feeb1cc6c5a51190dce308b297b9048a89f302a4fae168b59761d3cb1effa71ebd9112ccb1260007028d01e8d5020006028d01c31cb7200aa706001a03be01df01040000080402040202020c0206041302472801010b17000610d8010702060402021008022c1b171a0c070610000609ff010107008104000909f6010601d80117a4df83c09506000601d20109fdbb81c08906000c01cc0103a9e980c08306000701c601ffbf80a6b505000601c00174918091bb05000501bb01369980889305001401b60106f2c0a0cf05004c01b1012701001b01b1011fab010fdb0245ee9d8ac0bf0aa926f109860dfcb9828cf306acf780fa9d04d49380d9d1028efd80a8df01a2cb8098b95595808ce726db8085e9179d8083bf07df80819507afceddab02bac4f4b902a695b5c501bcdcc5ef58000515b201f497a51ccc8acb119486ad08b3e7f7048aef9d02a5b3cf68c9b961e6c51f85a91ebd9112cfff26000702a401e99b02000602a401cd1cb7200aa906001a03d501d501000503d5010602a90117b2a3fbbce306000602a3010a83a1d9becf06000c029d0103abe0c8bfc50600060297010280d3c58cc306000602910174d4c2a8cd050005028c0136b8c18ab505001402870106f6c1a99905000506f6010a01fd01050a82010501f80101b1a6d5850500050a82010187b585fb7ed2bcdf7be3ffe156968fb750cbe0eb4ee2c5d53f98e0d33b8cf1d739e1eee92d91d7a92a9bbef529a1aacb1cdcdabd1b8acdff1aeecaf91aa0ecc719aa8c9318e0e6ad49003101b1013a01001b01b1011ef5010fbb024696ebf2b6a90aaf26f709860e84c8e3d7d506b0cfd09c9b04d6edcbf2c702909ac5b48901a3a9c39f9f55c6c1d9c126f1c0e2ef17aac0bba907e3c093e307b3f3a9dd02bbfbe39f02a7c0b8b301bdcaa1f958000514f80198e0d31cdcdabd119e838b08b8d9b1048d9f9b02a6de9969869f629fb31f97af1ebd9112dae926000701d301eaed01d4e5689f33eb1cb7200aaf0e001901d3010fba02000516a2010601d80117fefff8d49d06000601d2010aa492a1b6b106000c01cc0103b6dbb5e7bb06000601c60102879da0a4bd06000601c00177d38ed6b305000501bb0137eb86eccb05001401b601078d9cd9e705004c01b101270ad103001a03a601e3010eb70247fcffe9fcd70ad1279909860eb2cce1ffab06c5c5e6dce504e699cbaab9029797a29ef701a7c194c5e157df8ae1bf27f184f29117f782f7d707fd80fd9d07cc9885a302c48881e102af89c8cd01c2b881877be3ffe140e880ad1dbaf4c311d6c5f508d4b1cf049ad9e502aea4e76bdee164e1cd1ffdd11ebd911398970182000701f501f49302000601f501951cb7200ad106001a03a601b101030000060d0104260a150313053209030901011016000906c3011cb9020004000601dd01188cc4f0d0eb06000601d7010aa9f8f9b4f706000c01d10103b8d2fde6fd06000601cb010288b1e58acb06000601c5017896d0edc505000501c001388ac7eeed05001401bb0107919de2b1050005038c014c01b101280ad703001a039b01b8010e9f0248a5ced1f2c10ad7279f09860ebadcc3ca8d06c99eb5fee304e8f496c3af0298b4e7aaa101a89fd7ccc75890ccae992887c5cf971884c3afc10881c18feb07d0bcd1d502c5bef0c702b0b4cbbb01c3a5dd9157000501ea018cc9db1dcbc4b511e0c2d308d9a389049d89e302afcfb16c9bc7659abb208fd71ebd9113a38126000701ea01f5e502000601ea01b31cb7200ad706001a039b019c010400001c8f020009000601ec01189a89e8cdb906000601e6010aafdfd1b3bd06000c01e00103bacac5e6bf06000601da010289c6a9f0d906000601d40178da9384d705000501cf0138aa88f18f05001401ca0107959eeafb06e2bbfea70a000a01c00102a0e9aa8d05000501bb0101b7b9aeff01ada5ccbb0a003d01b1012b01001b01b1011c8e010e890248ce9db9e8ab0add27a509860ec2eca594ef06ccf785a0e104ebcee1dca50299d2acb5cb01a8fe9ad3ad58c28dfaf3289e86ac9d189283e7ab088681a2b907d4e19e8702c6f5dfad02b1dfcea901c493b99b58000501f201b193891ddc94a711eabfb108de94c3049fb9e102b0f9fb6cd8ad65d3a920a1dd1ebd9113adeb26000701f201f7b702000601f201d11cb7200add06001901f2010e8701040000020101040510032d03131c1b0e0301030101121900090397011bd9020004000601d80118ac90b39ea10ecdd6d1f8c70ab7bdf1b1c512000c01c60103bd94d0bb9706000601c001028b8cb0a3c106000601ba0179b495f8ef05000501b50138d48a9ee705001401b001079acaf6b305004c01ab012701001b01ab011bd8010df1024984b199dae30ae527ad098606d1ed99ce8904ef9cf0d2ed029ba4b39a8301a9fc9edcb55984908beb28bc87a8a518a484b1e3088c81bba107dabcd99f02c8e9c8b502b3c3d29101c5a5ded37be3ffe141e1f4f11df2a9bf11f7e5d908e4d6bb04a2cf8902b2ddb36da9b5669f9120b9e51ebd9113bca37d000701e401f9cf02000501e40135f91cb71f0ae507001a038f01ec010400000e0502035407280d020c08030c12000a06ad010601d30118d4df9b948b0ee685f6d8ed0ac8f1f9ad9712000c01c10103c2fba8b9dd06000601bb01028ec9fed5eb06000601b5017afedcbea505000501b00139b2cda5cd05006001ab01260af703001a039701e7010db90249fe9dd1bca10af727bf098606dcf787b48304f7acd29dcf029efd82bc8101ac97e7f0e75a98d4f1f928ffc9bfb718ccc5d9a10899c1f38b07e7aabeb502cd8e94e702b7c4dadb01c7eef2f17be3ffe142cfd0fb1ea499951295dbf308f3aae904a9df8302b6dd916edfe767c9db20eff71ebd9113dce17c000601ec0102fec503000501ec0136d31eb31f0af707001a039c01b301030000140c3002021817101f0f070103120009039c011aad020004000601d80118eba7b8b98d0ef3caeed5bb0ad2c7e1aae112000c01c60103c697f5e3cb06000601c0010290c1c6d5ad06000601ba017befa08fc305000501b50139e78efedb05006501b0012701001b01b0011aac010d9d024ac1f6a9aba70b8127c9098606e38ae0ecd504fbeea4f1e902a183caf9c701adb5acfc915aeb97c78f29a58adac118e386b6a708a182928d07eebce8b307ada59eb702cfbef89102b9e1dfbd01c9a5e1d77be3ffe13ee0acd91ebff3d3118ed28108fbbd9f04add9d502b8f9b76fc59168a8bd218e811ebd9113eee70182000701eb0181a302000601eb01851eb3200b8106001901eb010d960104000009040811010810602c04181818010e15000a0384010601d801198af2fb86c30f86c4fd83f50ae08cd9a7af06ebd9c4bbfb18000601c00103cad9c8b7e506000601ba0102939c91eea306000601b4017d8ce59aed05000501af013ab0d1aed505006501aa012701001b01aa0119df010cf9024ba0d8f193c90b8f27d70986058296ff81a702a3f396e9a901af91f48bff5bdedba4e129d9ccb3cf1982c7b8c908abc2bdc307f8bceffd07b6d2b2b902d2e9cfff02bcf0e69301cba5e3997be3ffe13fb094b71ee6d8dd11a4b48f0986f0d104b39efb02bc87b970d2ff69ad9321b88f1ebd911488890c9bd1068c9d03858d01d4e56fbb37cb1eb31f0b8f0a9109bd0983038101e701a5694d372321150f0b07050301130cef010301ae00250101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_11Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,2,true⟩],1823,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 295 0x118d0201000011810800051b01eb020f0115170824260601100a0510e91000053101d90100050601d10100050601cb0100050601c90100056301c3022004131d151a1911060d010901020e0510c11400051901c1021a1413210a4105040302050101010e0510bf1400051701b5021001030404270313184d01020c0510b30203000010a50208074e12585b110404010a022500061a019f0100051a019702081311081503440417010d0c0c050200001083020100001081020100000fef0210140f0504291a020201181803010807040212050fed3800051b01ed02101c130904141601012013110201010110050feb020300000fd5020f01041c18171404190710010d07010410050200000fcf02181903040f0c0a072b050d0208020e05024600430101000100
      (by decide) ⟨911, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block56 (.nil))
      35 281 0x13a102010000139d020d1807182c1c15010909050201010e05139b1b00053d01eb0100051c01e30217040f29012f210f010c0104070110000501d70112df0200052101cb020e031e011814160301011405180e0308100512c91600051901b50100051901b1020e0832051d18260b080512af02030000129d14000506018f0201000012850700053601fb0205020410192c0704102f05010c0511f91200051901f10204043118060a08182902010301010e0511ef1400053f01d30100050601c90100053901c30223011c07011014151b18020b06030201100502000011bf021b05011b17190626040b0d030e050201100511bd0203000011ad02010000119f026f180829071701191807060301080e05024c00450101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block57 (.nil))
      36 312 0x15d90200050601cd0201000015bb020505160d250f0910041c020b04080e0502000015a102150f181717020b1d0701091116010e05152f000501a1011595021102051814040f140d12061404020e09100515931700051b01ff02080708010f0915170301180507090301100514fb1600051b01f3021a060413050f18211814040408010804100514ef1600051501cd021e0415212321140715010a0514c91000053b01c1021506150413110c180414180d05030301100502000014b11900050601ab0100051d01a102331f152e04030901050402020c05149f02030000149302010000148d1e00053201ff022226030918110b11031e0c0204010e0513fd1400051301e5020627320230081501080513e30203000013b70201000013ab02230f01140b10012e021204030c0513a902032d00470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block58 (.nil))
      36 306 0x19d10200050601c50100050601b1020100001993020301011703111d0201900e020616050e05191a000501f90118eb0200050601d90100050601cf0201000018b3021d07180e220b1110031910090c0518b1021c15271d0501160317040b0301030301100518af2d00055e01fd020e2f012906160208130c05060c0517fb1200051901d3020e0e02170118060b06191b1104010e0517cf0203000017cb1a00052e01bb022c011f11141827040a0101010c0517b902392317341101071a0c0307010c0517b70205000017b32900050601a302010000178b020f0417071625150907180c020a010e0517891a00052101dd0201000016b1020e0405011701070c2e04151e0d010803100516ad0203000016950207072e1a241f050d010505010c0516910203000015ed02013b00450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1297,2,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block59 (.nil))
      26 1971 0x20fb02000a9526dd098601e7e4e1c5dde34da1cb979fa149c8dba8f59f44e6ebdae2b318c2f3e2fcb516f7cec8f6910edbabeecad306d888a6d0bd04cb8fdbb19d029dadb7c5bf01a08ff681e553effae2bb28e1f5d38916effec9b30893caddb507cfffc39102b5e3ade56b000601d101b9eee8a354be80ed08000501d10194d5cf03000501d101a3c38b0482f9f902a0fb8366fee560a9811ec9951ebd9112abf308ab9d068c9d02e3df23000601d101e91cb7260a9506001a01d101fa01000604ed019726df098601e892afc2a6914db0e5968cdb49d798a1cce544f4b0d2df8118c7ddb5eef716fc909bcaab0ede9eb9f5e106d9b0e092cf04cc839f8eef029de5cadbc501a0afb784875480bba6d928e9f8b1d316f4bedc8108959889f707d1bfc9ab02b6a0a88766000701ce0193b1d154ced0df3de1f1ed1c9a9af510ec93b508a593c90483dfa302a1b3f167938760bbfb1ecf971ebd9112afc108acef068c9d02e4a537000501ce0132f31cb7260a9707001a01ce01e50101000020bd02000a9b26e3098601e8edcbbbb6ed4dcf9993e7cf49f49292fbf118d1b0dbd3fb178593c0f2df0ee483d0cbfd34000701ce01f6d6c5c3ff029ed5f187d101ac80aa9e9754a1bcaf9528f9fdeee716fdbf819d0898b2e2fb07d4bfd5df02b79a9ccb2f000601ce01badcc4ad7cde948b3e9eec8f1ca5a5c110fce3a714000501ce0185a9f702b482e367bbcb66d6a11edb9b1ebd9112b6dd16000701ce01e5b102000601ce01871cb7250a9b06001901ce0120bc010200001fc902000aa726ef098601eaff9fa6e9814eaab58cf8ab4acaffe7899518eeaacd838717a09db0ebfb0ef5b394ced135000701cb01fcbbdc9a9b02a1a6e48bf501adcabc87935584bfc8c929aa8ea6a31798bff0f108a282ee8707ddbffafb02ba87fa972f000701cb01b7fcc17df0dfd73ee7feeb1cc6c5a51190dce313000601cb0189f302000501cb01b59766d6a11effa71ebd9112ccb10e000701cb01e8d502000601cb01c31cb7250aa706001a01cb01c8010006039901a926f1098601ebaceda3b1af4eb9cf8be5e54ad9bcdfe0db18f3949ff5c917a4df83c0950ef8a5dff9df2a000601ce0104fdb79ffdf502a1def7a1fb01adec94adfd5595808ce729b29184ed179d8083bf08a3d09ac907df80819502bac4f4b930000601ce01bcdcc5ef7e8996f93ef497a51ccc8acb119486ad14000501ce018aef9d02b482e368c9b966d6a11f85a91ebd9112cfff16000701ce01e99b02000601ce01cd1cb7250aa906001901ce011fb5010100001eff02000aaf26f7098601ecb5d7998ab94ee79d88ae934b84f3c9e7ad1981d198cd8f17b2a3fbbce30f80fdc1fb8935000701cb0180a9eba98302a387b0e48d01aed19da2bb55c6c1d9c129ca99a0cb17aac0bba908a8b8a08f07e3c093e302bbfbe39f2f000601cb01bdcaa1f97ed2bcdf3f98e0d31cdcdabd119e838b14000501cb018d9f9b02b482e369869f66d6a11f97af1ebd9112dae916000701cb01eaed01d4e5689f33eb1cb7250aaf0e001901cb011efe01020000000ad12799098601f2bd84ded8c750e9d6f4f2ed4cfaffcdb7d319d3d599e7f117fefff8d49d0fb299c2d7f732000701ce0190ddebc7fd02aac1f6daf301b38dfab6c557df8ae1bf2ad2c7e8b517f782f7d708c3db94f107fd80fd9d02c48881e12f000601ce01c2b881877be3ffe140e880ad1dbaf4c311d6c5f514000501ce019ad9e502b482e36bdee166d6a11ffdd11ebd9113989716000701ce01f49302000601ce01951cb7250ad106001a01ce01eb010100001cc102000ad7279f098601f3c5eed4b1d15197a4f1bb9b4da6b6b7bea519e29292bfb7188cc4f0d0eb0fbaf1a4d9a134000701ce0193d0b6f38b02abeab09d8501b3f383ab835890ccae992aead084931884c3afc108c8c39ab70881c18feb02c5bef0c72f000601ce01c3a5dd9104000501ce018cc9db1dcbc4b511e0c2d30b000501ce019d89e303000501ce019bc766d6a1208fd71ebd9113a3810e000701ce01f5e502000601ce01b31cb7250ad706001a01ce01c0010200001c9702000add27a5098601f4ced8ca8adb51c4f2ee83c94dd1eda1c4f719f0cf8b96fd189a89e8cdb90fc3c986dacb34000701ce0196c3829e9902ad92e9df9701b4d88c9fc158c28dfaf32b82d89ff1189283e7ab08cdab9ffd088681a2b902c6f5dfad2f000601ce01c493b99b04000501ce01b193891ddc94a711eabfb10b000501ce019fb9e102b482e36cd8ad66d6a120a1dd1ebd9113adeb16000701ce01f7b702000601ce01d11cb7250add06001901ce011c96010200001be102000ae527ad098601f68590bcac935281dae9b9b14e8be184a38f1a83f5d6e18518ac90b39ea10fcf93b4878309e6a0a1c5f1059ab191ad8102aef3b6b7af01b5deedbae95984908beb2ba2e39a9918a484b1e308d3e0d285088c81bba102c8e9c8b502b4e9b9a101c5a5ded37be3ffe141e1f4f11df2a9bf11f7e5d908e9b4eb04a2cf8902b482e36da9b566d6a120b9e51ebd9113bca30c9bd1068c9d02f9cf01d4e56fbb35f91cb7250ae50a9109bd0983038101e701a5694d372321150f0b07050301131be0010200001aef021e06150201181305090c330d010b0e051ae9020300001ab30201160101130541071a0b04010202020110051aad0203000019e502060602011918120402760b27020a0c01100519e3020302a100310101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1297,1,true⟩],1823,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 308 0x118d0201000011810800051d01eb02251712030815020f0a1b15010c0510e91200053101d90100050601d10100050601cb0100050601c90100056d01c3020d0801100c102b0a3c02080302010e0510c11400051d01c102100309030118170d1d0717011b0805070101120510bf1800051901b5021924050806121502191a120103010e0510b30203000010a702080605030c1018181829060104050b05102c000520019f010005200199020606012b050c0c5c0f090301130b1b07070212050200001083020100001081020100000fef0213011817052d1b21030505030c050fed3800051b01ed02010803012f051312071107150612030110050feb020300000fd7020d3402010828060e0413040a0f010e050200000fcf0219070b0a0318184404040503040106021005024600430101000100
      (by decide) ⟨911, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1297,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block61 (.nil))
      35 320 0x13a102010000139d020a06074d0f05072008030e1400055e01139b0200053f01eb0100051e01e3020705021503180626040c0c1602090e02100502000012df1900052101cb022202240a040a2f010a0e170311040101100512c91600051f01b50100053401b102310501041e07040101251c0701010e0512af14000515019f020b074e14140f110f09010a05129d0203000012910201000012851c00053801fb022202242904020d0b1902080f0c0511f91200051b01f1022207031c181404180b080517010c0805100511ef0203000011d31c00050601c90100054401c3020c081a2d2401181803060a0401010e0502000011c102152b01070c1f3005080907010c0511bf02110113030224012201390f010c0511bd0205000011ad02010000119f020c0d07181305180a0b02010414170a0e01011205025b00450101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1297,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block62 (.nil))
      36 367 0x15db022604080a1a1107040a2c0c0101010e0515d91500053901cd0201000015bb021709111e191106090e0218030601070502190006019b0115a30208010205142f015c0e0e35050e010e05159f020300001597021a0f09230a0108060804180511030e0515932e00051b01ff020a0b03141c14130206010b0d21030904100514fb1600051b01f3021105250c01131601030e0b02170a020e100514ef1600051901cd022b1f0c0c041202170106030c01030e0514c90203000014c10214160101180c05040201181a070801050101120502000014b13400050601ad0100053001a302021917190e0201061918110601010e0514a1020905042e1a3b0808070608010c05149f02050000149302010000148d3100053a01ff020102201103080c041818220a04010e0513fd1400051b01e7021204022b2e0616030d0a010901080502100513e30203000013b90201000013ab0209040c0c1811030f09040c3606010e0513a902033700470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_11Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1297,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block63 (.nil))
      36 561 0x19d10200050601c70201000019b302000b9927e1098601eee2c2b4edd34fcbc0e6f9f14be4b1c982cf46f092aac4a319a1bb98abc517d0868e96e10f9489f580c3099582d1da9d04dce7cfd1ad02a5f9dfa6ef0195a5c99e8d4e99e3a89329ff8dced915a9f896cb08b382dcc506e2bbfea702d59ab3a9028e8f82890188e1ade9449ef0d51f82b39b12ce9edd09dfebc304f4d1bf02bea3df71b8a96a8bf521d6991ebd91149a8f0c9bd1068c9d0387eb01d4e56fbb37fd1eb3250b990a9109bd0983038101e701a5694d372321150f0b070503011319b2010200001993021a0202021817012009120d1a0e090e0519910203000018ed01f000050601d90100050601cf0201000018b302120d01250b1812060c0a011b080c0201100518b10212091a011a152c071808010701010601100518af3100056601ff0207022a08180f2c0d020f050101010e0517fb1400051901d30208060a0a2608060f0801390d01020e0517cf0203000017cb1a00053401bb02110a0118153210090b0b060c07020e0517b9020c2c0c0b0f021f0111071701030a0b01100517b70205000017b32f00050601a302010000178b02130203240d1911070423080110020502100517891c00051d01dd0201000016b3021915130932181a06010e01010c0516ad020300001697020e08051917190e071301061918010e05169502430426070103042506010c08041a070b0401120516910205000015ef021b14050b112901011914041005040e0515ed02036300450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block64 (.nil))
      26 2322 0x20fd02000a9526dd098602e9a5b9bbf8c101d8e3a2bdc8a748a18bbf988d44e6ebdae2b316f7cec8f69115b9bed085bd0de1af9293d736000701d201cb8fdbb19d028aefefadd301a08ff681e54eb8d2df9f268ffdcfd515b2adebb707cfffc39107a1aa89af02b5e3ade502a1dbac8101b9eee8a373e1eecd39f8d5cd1c94d5cf0fe6dd9508a3c38b0482f9f902a0fb8366fee560a9811ec9951ebd9112abf308ab9d068c9d02e3df6d000601d201e91cb7260a9506001a01d201fc01000603a7019726df098602e9ecc5a1eebb01d98df6adf5bd48afa7b9fcbf44f4b0d2df8116fc909bcaab15bddaee89cf0de489ddaccd099582d1da9d04cc839f8eef028ba4b186e101a0afb784874ec88abae52697bdeed715b6c8d5ed07d1bfc9ab07a2e0f89502b6a0a88702a294acfb01ba93b1d173e1eecd3a8488ff1c9a9af50fe9eb9708a593c90483dfa302a1b3f167938760bbfb1ecf971ebd9112afc108acef068c9d02e4a501a5000501d50132f31cb7260a9707001a01d501e70101000020bf02000a9b26e3098602eafadceddaaf01d9e39e8ecfe948cbdfafc5a3458fbac2d89d178593c0f2df15c693aa91f30de9bef3deb9099e88a4ac9f04cdeaa6ca93028c8db4b8fd01a0eeb988cb54a1bcaf9526a6beacdb16fdbf819d07d4bfd5df07a5ced5e102b79a9ccb02a386aeef01badcc4ad7b000501cb019eec8f1ca5a5c110fce3a708a8b4c50485a9f702a2a5cd67bbcb60e1ef1edb9b1ebd9112b6dd26000701cb01e5b102000601cb01871cb7260a9b06001901cb0120be02000606bc01a726ef098601dbe395b0deed49a187909fcf45e0d892c3f117a09db0ebfb15dfbcdeaadf0df9deb6f3fd09a8f5badbbb04d39fbcfbff028ec8becfd101a2abbf96975584bfc8c926d3bfe6e71798bff0f107ddbffafb07ae97eec502ba87fa9702a5dcb4cb01bcb7fcc16a000501d501e7feeb1cc6c5a51190dce308b297b9048a89f302a4fae168b59761d3cb1effa71ebd9112ccb126000701d501e8d502000601d501c31cb7250aa706001a01d501c9010100001fb702000aa926f1098602eeecafb7948501dc8de9a18c8349afa38b848145ee9d8ac0bf17a4df83c09515e3d8fcaef10dfcb9828cf309aadcfeb8d504d49380d9d1028efd80a8df01a2cb8098b95595808ce726db8085e9179d8083bf07df80819507afceddab02bac4f4b902a695b5c501bcdcc5ef7be3ffe13ef497a51ccc8acb119486ad08b3e7f7048aef9d02a5b3cf68c9b961e6c51f85a91ebd9112cfff01a6000701ce01e99b02000601ce01cd1cb7260aa906001a01ce01b6010200001f8102000aaf26f7098601dd8de4f293c549d9f6fbb1974696ebf2b6a917b2a3fbbce315f0add6bba70e84c8e3d7d509b093c9d0a304d6edcbf2c702909ac5b48901a3a9c39f9f55c6c1d9c126f1c0e2ef17aac0bba907e3c093e307b3f3a9dd02bbfbe39f02a7c0b8b301bdcaa1f97be3ffe13f98e0d31cdcdabd119e838b08b8d9b1048d9f9b02a6de9969869f629fb31f97af1ebd9112dae9019f000701ce01eaed01d4e5689f33eb1cb7250aaf0e001901ce011f80010200001ced02000ad12799098601e2e2f6e893bb4bcbd2a2dbe947fcffe9fcd717fefff8d49d16b88dd581d90eb2cce1ffab09cef3c980dd04e699cbaab9029797a29ef701a7c194c5e157df8ae1bf27f184f29117f782f7d707fd80fd9d07cc9885a302c48881e102af89c8cd01c2b881877be3ffe140e880ad1dbaf4c311d6c5f508d4b1cf049ad9e502aea4e76bdee164e1cd1ffdd11ebd9113989701a0000701cb01f49302000601cb01951cb7250ad106001a01cb01ec01020000000ad7279f098601e3e2f2b99afd4bf6a69388ff48a5ced1f2c1188cc4f0d0eb16c4e2af8e8f0ebadcc3ca8d09d4aa9498ab04e8f496c3af0298b4e7aaa101a89fd7ccc75890ccae992887c5cf971884c3afc10881c18feb07d0bcd1d502c5bef0c702b0b4cbbb01c3a5dd9171000501cb018cc9db1dcbc4b511e0c2d308d9a389049d89e302afcfb16c9bc7659abb208fd71ebd9113a38126000701cb01f5e502000601cb01b31cb7250ad706001a01cb01c101000601cb01dd27a5098601e4e2ee8aa2bf4ca0fa83b69548ce9db9e8ab189a89e8cdb916d1b7899ac50ec2eca594ef09d9e0dfaff904ebcee1dca50299d2acb5cb01a8fe9ad3ad58c28dfaf3289e86ac9d189283e7ab088681a2b907d4e19e8702c6f5dfad02b1dfcea901c493b99b6a000501cb01b193891ddc94a711eabfb108de94c3049fb9e102b0f9fb6cd8ad65d3a920a1dd1ebd9113adeb26000701cb01f7b702000601cb01d11cb7250add06001901cb011c9702000601cb01e527ad098601e68dbdcbd7974cd9e9eec7dd4984b199dae318ac90b39ea116e2a881ab8d0ecdd6d1f8c709e0feeea4e104ef9cf0d2ed029ba4b39a8301a9fc9edcb55984908beb28bc87a8a518a484b1e3088c81bba107dabcd99f02c8e9c8b502b3c3d29101c5a5ded37be3ffe141e1f4f11df2a9bf11f7e5d908e4d6bb04a2cf8902b2ddb36da9b5669f9120b9e51ebd9113bca30195000701cc01f9cf02000501cc0135f91cb7250ae507001901cc011be101010000000af727bf098601e98db0beeddd4dd9e5bfcf9f49fe9dd1bca118d4df9b948b1788a68fd0af0ee685f6d8ed09f1a2cfebcb04f7acd29dcf029efd82bc8101ac97e7f0e75a98d4f1f928ffc9bfb718ccc5d9a10899c1f38b07e7aabeb502cd8e94e702b7c4dadb01c7eef2f10185c282a742cfd0fb1ea499951295dbf309c29ded0187000501cf01b6dd916edfe767c9db20eff71ebd9113dce112000601cf0102fec503000501cf0136d31eb3250af707001a01cf01ef010100001ab502000b8127c9098601eae2d3f0cfcb4ea0f1a5c5994ac1f6a9aba718eba7b8b98d179db3a5e5890ef3caeed5bb09faa8a2bdcd04fbeea4f1e902a183caf9c701adb5acfc915aeb97c78f29a58adac118e386b6a708a182928d07eebce8b302cfbef89102b9e1dfbd01c9a5e1d70186bc96d1438ccb9d1ebff3d312a6abe509caf8bb04f4d1bf02b8f9b76fc59168a8bd218e811ebd9113eee70c9bd1068c9d0381a301d4e56fbb37851eb3250b810a9109bd0983038101e701a5694d372321150f0b07050301131ab40102000019e7020802081d1207181f0e29020602010e0519e5023d0b220d01301305170316010c0519e3020501fc00310101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block66 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩],1321,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩],1299,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_11Block48 (.cons rankEight1155Head1213component_11Block15 (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1213component_11Block31 (.cons rankEight1155Head1213component_11Block30 (.nil)))))))
      25 1915 0xa9b26e9098602ecd1d2dd85a901dae49884cfff48f6ddac9ad545b8b1b5a3eb1792e5e78bf915c693aa91f30df1d6d7baaf099e88a4ac9f04d0c7c7e8e5028dac95818b01a1cdd9b3ed4ee6f9f1f126bd95a4dd15befeaad907d984a0f907a9f7bfc702b8d2bfed02a386aeef01bbcb8cdb73000501d5019aefe31cb685e70ff0879b08a8b4c50487dca102a2a5cd67f8ed60e1ef1edb9b1ecf9712b6dd08b09305d9d902e5b101c781689f33871cb7260a9b3b001901d5012081010100001f9102000aa726f5098602effe968abaad01dce5a6ecd69b49ccb7cef2894689ff91f6b717adffdba7bd15dfbcdeaadf0e81ffe9fe8b09a8f5badbbb04d5fff8d4d9028fe8d9e0d701a38bcfba814fc3c8979526eab1b2b115d89fa99d07e289f0bd07b2c5e28302bbc1f68102a5dcb4cb01bda7c6e77c000501ce01dfa48f1cd7b9a31082dba708b297b9048cbf8502a4fae168f38161d3cb1effa71ecf9712ccb126000701ce01e8d502000601ce01c31cb7260aa706001901ce011f90010200001eff02000aa926f7098601dd9093fe81f549dadbffaba74697cc8c849917b2c48481b315e3d8fcaef10e84dc82b48509aadcfeb8d504d6f480e6d702909dbac5f901a3aba390af4fd2fff2db26f1f689ff15dcba93d307e3cae8b307b3fdbd8d02bbff94af02a695b5c501bdcca5e973e1eecd3aead7c11cdd81ed1085e9a908b3e7f7048da4eb02a5b3cf6987af61e6c51f85a91ecf9712cfff01a0000701d201e99b02000601d201cd1cb7250aa906001a01d201fe01000604ee01af26fd098602f29bedd3b38501de90dbb285834a85c990d78146c0b2faadbf17c090fe8f9515f0add6bba70e8cf0cbd5f309b093c9d0a304d9d0999cd10291bbdcf5df01a48a9e93b95081a785ad2788c490e915e98ad2f507e88dd09507b8a4ceab02bdb6efb902a7c0b8b301bebac2ef73e1eecd3b8cf1d71ceddbcb108f93af08b8d9b1048fd69d02a6de9969c4b9629fb31f97af1ecf9712dae9019c000701ce01eaed02000501ce0133eb1cb7260aaf07001901ce011ec9010100001cbd02000ad1279f098601e3e99ad8ebfd4bf8b3c8a3ff48a7cf9697c1188d9ab287eb16b88dd581d90ebb8feaeb8d09cef3c980dd04e985a3ceaf0298bccaafa101a8a4accfc75287da99d32888d3e29716b0d2e48b0881ddc6eb07d0d7dad502c5c7f3c702af89c8cd01c3ab929175000501ce01cedba91dccadb510c481d108d4b1cf049d98e302aea4e76c9ec764e1cd1ffdd11ecf9713989726000701ce01f49301d5e3689f35951cb7250ad10e001a01ce01bc010200001c9302000ad727a5098601e4e9e28cef8b4ca3a0d9cfd948d0b684c0e7189ae7ac95cd16c4e2af8e8f0ec3a4b48cfb09d4aa9498ab04ebe1bc84a90299daecdf8701a983a7d2d152b681aca5289fa1e98116bda3a3ad0886a0aecd07d4feebf302c6ffced102b0b4cbbb01c499af977cada5c73cf0f5bf1ddd879310cdabd708d9a389049fca9502afcfb16cdbd1659abb208fd71ecf9713a381019f000701cb01f5e502000601cb01b31cb7250ad706001901cb011c9202000506b8010add27ab098601e5eaa9c0f2994cce8deafbb348f99cf2ea8d18a8b4a6a3af16d1b7899ac50ecbb8fdaee909d9e0dfaff904eebdd4baa3029af98f8eed01a9e2a2d5db52e4a8bef728b5efefeb16c9f3e2cf088ae396af07d9a5fd9102c8b7a9db02b1dfcea901c587cc9d6b000501ce01938fd51dede0f110d6d5dd08de94c304a1fbc702b0f9fb6d98db65d3a920a1dd1ecf9713adeb26000701ce01f7b702000601ce01d11cb7250add06001a01ce01e9010100001bb502000ae527b3098601e795de86a1814d879face0ab49afd0dba19518bac5c98b8716e2a881ab8d0ed6a9df86d109e0feeea4e104f28df5829b029ccc92a3f501aae0f1af9353a287ad8f28d482cea316dadf8ca70890e6f68707df84e9b902caaca39302b3c3d29101c69ac8a57cada5c73dc0dd9d1e84839910e38de508e4d6bb04a592df02b2ddb36dea93669f9120b9e51ecf9713bca3019f000701cf01f9cf02000501cf0135f91cb7250ae507001901cf011bb402000501cf01c702000af727c5098601ea97b4a2aaab4e87e6e0e3b94aaa85a69d8718e3acb7b4ad1788a68fd0af0eeee7baec9b09f1a2cfebcb04faa2bea48902a0a6f9b3a701acfde2b8b15ace88f2ef2997ece2e118db8e8887089eafadad07ebfa9d9302ced3b4b102b7c4dadb01c8e59fb70185c282a742f78abd1eb690b312a0bd8509c7ef9b0183000501d001b6dd916fa1b167c9db20eff71ecf9713dce112000601d00102fec503000501d00136d31cb7250af707001a01d001c6010200001a8d02000b8127cf098601ebedd5f984ed4ecf9cd381cf4aee8688e1f145d899f1af9b18fa8282f5fb179db3a5e5890efcb4b4f9fd099ab99cf1eb04d2d787c7b502a2aeddadd101a297df93bd4ec88abae529bdc498e715b6c8d5ed08a5f484fb06e6bd86f102d185cc97028e8f82890186bc96d143b4a8eb1ed1fba512b196e309d0cefd04f4d1bf02b8f9b770879768a8bd218e811ecf9713eee70c9bd1068feb0381a301d5e36ffd37851ec5250b810a9709bd0983038101e701a5694d372321150f0b07050301131a8c010201d300370101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_11Block67 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩],1321,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons (rankEight1155Head1213component_11Block66 hcut03 hcut04) (.cons rankEight1155Head1213component_11Block65 (.cons rankEight1155Head1213component_11Block60 (.cons rankEight1155Head1213component_11Block55 (.nil)))))))
      17 870 0x10020201011a13020101011301041815011a0d0104040201181900051a010804020101021817011818160213040d02080201140000000019000a06b101f1020003000601d80116f7cec8f69106000601d20109ea8fb1c4f506000c01cc0103a3afe5eca706000701c601fbcff0a7b105000601c00172aff8eeff05000501bb0135affcd5f705006501b601270a9503001a038901f00110bf0244e6ebdae2b30a9526dd09860de1af9293d706a0cfce88f904cb8fdbb19d028aefefadd301a08ff681e553effae2bb268ffdcfd516effec9b307cfffc39107a1aa89af06e592848302b5e3ade502a1dbac8101b9eee8a354be80ed39f8d5cd1c94d5cf0fe6dd9508a3c38b0482f9f902a0fb8366fee560a9811ec9951ebd9112abf308ab9d068c9d02e3df0190000601d301e91cb7210a9506001a038901b801000506a7010601d80116fc909bcaab06000601d20109ec86f9c4b706000c01cc0103a482a8c1bd06000701c601fc81b1f48b05000601c00172c6b9cc8505000501bb0135babd81ad05006501b601270a9703001a03a301db0110b30244f4b0d2df810a9726df09860de489ddaccd06a1ed9394a304cc839f8eef028ba4b186e101a0afb784875480bba6d92697bdeed716f4bedc8107d1bfc9ab07a2e0f89506e6bd86f102b6a0a88702a294acfb01ba93b1d154ced0df3a8488ff1c9a9af50fe9eb9708a593c90483dfa302a1b3f167938760bbfb1ecf971ebd9112afc108acef068c9d02e4a50190000501ed0132f31cb7210a9707001a039e01ad010300006e051d130514020217011502090b051602011218000903890120b3020004000601d301178593c0f2df06000601cd0109eff689c3bb06000c01c70103a5a7adebe906000701c101fce4b58dbf05000601bb0172f3bb869105000501b60135cfbdd89905006001b1012601001b01b10120b20110a102458fbac2d89d0a9b26e309860de9bef3deb906a4a89daaf704cdeaa6ca93028c8db4b8fd01a0eeb988cb54a1bcaf9526a6beacdb16fdbf819d07d4bfd5df07a5ced5e102b79a9ccb02a386aeef01badcc4ad7be3ffe13e9eec8f1ca5a5c110fce3a708a8b4c50485a9f702a2a5cd67bbcb60e1ef1edb9b1ebd9112b6dd0c9bd1068c9d02e5b101d4e5689f33871cb7200a9b0a9109bd0983038101e701a5694d372321150f0b07050301131099010401b5001b0101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1213component_11_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩],1321,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1213component_11Block67 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R2_H4_R1_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false),(1289,1,false)] 1291 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false),(1291,1,false)] 1293 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false),(1319,1,false)] 1321 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false)] 1321 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false)] 1285 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1213component_11_closed hcut01 hcut02 hcut03 hcut04)
