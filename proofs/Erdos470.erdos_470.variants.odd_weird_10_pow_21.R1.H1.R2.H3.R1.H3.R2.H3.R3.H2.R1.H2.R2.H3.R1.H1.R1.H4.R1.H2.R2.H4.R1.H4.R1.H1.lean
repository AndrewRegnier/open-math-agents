import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H2_R2_H4_R1_H4_R1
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
  private theorem rankEight1155Head1229component_07Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1427,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2133 0xfb902000db92b93098614a5abc4f1d9099ccdfcb3d706e1e3eca5f30389c4d4919d01ec8fcc8aab7bd7b485b5389c8c82bb21ddd481bd0b9f9c80bf0ac8c7eab1098cf1f1ef03c2eda3bb0384a5fba501e8fd96e37afaf2b340b497ad23a6ae8f11c8b4f565000501b20185bdb903000501b20195f2bb56d1e728b8b918a1ef0c000701b201d6cb02000601b2019d21b9200db906001a01b201b801000506f401b702000dbb2b95098614a8adf2be9b099dfdcba7f506e2e4d0ea890389ff998da701ecb2dbeeb17be9e6fcef38a4bab8e121e2d6a2870ba0f28bad0aca9183a3098e9f95bd03c3b0abe10384dfdcbf01e99fead97b8d97c940bde1d723abce9d11cb83af64000501af01869dbb03000601af0188e156d1e728bebb18a5bd0b000701af01d79102000601af01a721b9200dbb06001a01af01b601000602ed01c52b9f098614b7b9d6bce509a4ebd5ed8b06e7e8c7bef7038ca3f1f9d901ede2aae2cf7cc5e5d29138cea2c89f21fbe1c4f90ba9a0c1d30ad1feffdd099581c7c303c5ffd59f038780c2c101eacd8ea77be8d1b740edd5a923c5eee311d88bd10999bbdd0589fdc568000501be0196f89f56d1e728dcc518b7c30c000701be01d9ef02000901be01200dc503001a01be01a901010000132a19051401141c03190a10000705d7010f9f02000dcd2ba7098609aaaa91be8306ebebd9cfcf038e8e85ea8101eeeee9f2e77d8fb1aff938efdca1b7228feac7a10baff8ed8b0ad8a3e3a5099ab6d5fb03c88bf6b70388e7c7a901ebd7ddff7cb1e68f4193fed123daef9b11e2c5b95f000d01a90197d1b756d1e728f4cd18c5fb0c000701a901dc8702000b01a901cd01001a01a9019e0100050bfd010dd32bad098609aeb8fe9add06eeee879c91038fbdd4de9f01efd8999ef97dc6ca96a73988e7c4a9229ef1a8ff0bb4fb8dd50adcffadfb099ebec0e503c9d58fa9038a94eaf701ecbfd9e17ce8d5d141b0ddcf23eacfc511eab0e75b000e01ac0194a956d1e72986d318d0e50b000701ac01ddd902000b01ac01d301001a01ac0197010100000f9102000dd92bb3098609b2c7eaf7b706f1f0b4e8d30390eda3d2bd01f0c1c8cb8b7dfde2fcd539a1f2e79b22adf88add0bb9fdae9f0ae1daf8d109a2c6abcf03cb9ea89b038bc28ec501eda7d5c37d9fc59341cdbccd23faafef11f29c9564000d01a80198d79b56d1e72998d918dbcf0c000701a801dfab02000901a8011f0dd903001a01a80190010200000f8902000ddf2bb9098609b6d6d7d49106f4f2e2b59503929cf2c6db01f1aaf7f79d7eb4fbe38339bafe8a8d22bcfeecbb0bbeffcee90ae6b6c3a740000601cf01cce7c18d01ee8fd1a509000501cf0141ea9bcb248a909911fa87c30c000d01cf01999a8d56d1e729aadf18e6b90c000701cf01e0fd02000901cf011e0ddf03001901cf010f8801020000120201020a012618140103240b01021001020301140000001002011d121e13010217062b02010e2d000a09f9010df12bcb098606fdf9eb9adb0396abdfa3b501f3e785fbd37fdac6968d3a869ff2e322ea9391d50bce86b0c70af4c9a3a931000601a701d1c38be301f0c7c4cb09000601a701c0b8c524b9b1971291c9cd0b000d01a7019ae2e356d1e729e0f11986f70c000701a701e5f302000b01a701f101001a01a701f30101030007059001ed02000df72bd109860780fc98e79d0397dbae97d301f4d0b5a7e5018091defcbb3a9fab95d522f999f3b30bd388d1910af9a4edff35000601a301d38ca4d501f1afc0ad09000601a301dd97c324c991c11299b4fb0b000e01a301a5d556d1e729f2f71991e10b000701a301e7c502000b01a301f701001a01a301ec01000501a301e902000dfb2bd509860782fde1efc90398d0b88fe701f596d4eff10180b6c4ebaf3ab08882a123839eb4c70bd6b4e6ed0afcb79fe335000701a30192b5a101f1f4e89908000601a301f0ac9724d3d1dd129ed1ef0b000e01a301d2a156d1e729fefb1998fd0b000702c601e8d102000b01a301fb01001a01a301e801000501a301e702000dfd2bd709860783fec6b3df03998afd8bf101f5b9e4d3f70180c8f7e2e93ab8b6b8c72388a0d5910bd88af1db0afe80b8d535000601a301d4d5bdc701f297bc8f09000501a30142f9f6c124d8f1eb12a1a0a90c000d01a3019be8c756d1e72a84fd199ccb0eafbf06dab703e99715000a01a3010dfd02001a01a301e6010200000ed902000e892be30986078a83a1cce3039bea9af4ad01f78cc3ac9b0181b7a9afc53aeaccfeab23a6ae98cd0be28fb2ef0b87b7ce813b000601a101d7e7efab01f3e7b3d309000601a101b3b4bd22ea99d512b0f7850b000d01a1019ceeab56d1e72aa98919b29f0c000701a101d0a902000901a1011d0e8903001a01a101d801020000010700810ecf02000e932bed0986039e8ef3e0df01f8bc92a0b9018293a884e73b94b58de923bfb9bbbf0beabde9950b8fa5cabb390006019401dab798e901f594d7a109000501940143e3a88f2382fa9712bdffa70c000d0194019ddde956d1e72ac79319c4a50c0007019401d2f30200090194011c0e9303001a019401ce01020000000e9f2bf9098601fa8ef0f8dd018381d9d1c33bc6cbd3cd23ddc6fefb0bf4c2aaa90b98dcdfe72c0006018e01ddc9cacd01f6e4cee5090006018e019ce68b23a0d4b3070011018e019ee3cd56d1e72aeb9f19d9f90c0007018e01d5ff020009018e011b0e9f03001a018e01c1010005018e010ea72c8109860183cba5afab3be885ace523f1d081a30bfb9ad5e10b9f81c3af07c5f1ffa503dfd5ebe501f7ef9ebd0189fdfff344c38fb323b4bb9b11c7f2830999bbdd04979b9302c190a5019fbce556d1e72b83a719e8b10cb0a106dab703d88701ea8f7ad1439b21b91a0ea70b9309cd0983038101e701a5694d372321150f0b07050301130eb90101018b00390101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1427,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block0 (.nil))
      28 2317 0x10e502000cc92aa309861fcf97a8adaf12fca7cbb4e908cfe3b9c6c706a9b7eebca302eff6bdeced01dce0d8a7db73d18fe48534c7e4a1eb1fc4d5e18d0ac1c7a0af09f0c4f8c108c18aa7df03a5c1d2eb02eb83b7f501fcf4988d5b000601ec01cdbeb126a8f0a113e6cb990aafd28705bcd99702ea8adf018c91eb71b6db25e7c921000701ec01a7f105e3a9039ee908000b06a401c901001a01ec01e401020000040601030302301302035f0542190101100000000102060302010e07023d0603025506030212060147010a0b03011a34000a12de010ccd2aa709861fd99f95d78b1382aca6cded08d2c2d7af8306abb9b7c4cf02f0ebc7e58101dda6f7efe773f5f5d2f934d8c18eb71fcedaa2a10ac4f3b68b09f3d7aaa543000601cd01a6c7e3b701fdc4d5a109000501cd0148e4cbd526b5898513ecf1dd0ab2f8c305beb89302eafdfb018cbeb771dae725f3cd22000701cd01ab9505e3a9039fed08000b01cd01cd01001a01cd01dd010100001b07110912061404153003080f0213000908d201d302000cd32aad09861fe8aaf9d5d5138bb3afb3b308d6d1c48bdd06aebbe5919102f29b96d99f01de90a79bf974ad8eb9a734f1ccb1a91fdde183ff0ac9f5d6d509f8b2f4fb46000701b40190fca901febdb0ff08000601b401879fcb26c7ae9b13f6abc30ab7f29d05c186cd02ecaae5018d81a97290f92685d321000701b401b08b02000501b401b301000b01b401d301001a01b401d201000605d701d52aaf09861fedaef0aac3138eb5dcfff508d88192fffb06afbcc9d5a702f2d5dbd5a901deb3b6ffff74bfc1b0e134f9fae7cf1fe2e3a4c90acbcbe1c309f9fc8ded42000602ee01a8d484cf01fee5cfc90189fdfff34992e69d26cdbacd13f9bee50ab9c5bb05c1f68b02ece4b3018d97cf72a2ff268bd530000701b701b1dd05e3a903a1f508000901b701210cd503001a01b701cf01010000000b2ab509861ffcbad4a98d1397bce5e5bb08dc8fffdcd506b2bef7a1e902f485aac9c701df9ce6ac9174f6da978f3593868ac11ff1ea86a70ad0ce828d09fed7d8c308cda1e89d03aa9d9dc102ef8ba2df01dca0aeb9749f9fa940b2a28b24c4aae1680009079301e29cdb0300050793018ddac16b85b7269ddb21c493148fa50ab6d305e3a903a3bb01c9d169cf37df1ce7220cdb24001a01b701c50101000010b502000ce52abf09862095cea5d1b313a6c8c9e48508e2fe8aa1eb06b7c2edf6d702f6aa83b5f901e0ccb5a0af75d2d8ecb135bcee99ff208af5a9990ad8fcb8b30a86c5d4fd4c000601b501acecc6ff04000601b5019ea5968504000901b501b291eb03000501b501dbc8a703abddfd018ec9ff7ae5e156d1e726bbe5178aa317000701b501bfcf02000501b5013ff921b9210ce507001a01b501b40102000001070081109502000cf92ad3098613c4e091e19908f0da9fac9706c1cadba0b302faf3b58edd01e3abd388eb778ad696f53690beb8fb20bd8beefd0ae9d9a4ff0a96a1cdf14a000601ae01b28b99fb04000701ae019cdb9903000901ae01d6dc9703000501ae01e688c303b0faf10190a8fb7ca5e556d1e726f7f917aeaf17000701ae01c58b02000601ae01dd21b9200cf906001a01ae019401000502f5010cff2ad9098613cde79ac6df08f4e98c88f106c4cd88ecf502fca38482fb01e49582b4fd77c1eefda336a9c9dbed20cc92d0db0aeedbc5c90a9afd98c73d000601c701b3d4b2ed04000601c701a0e6fcdf04000901c701e1d8f103000501c701e99be503b2c3c70190ebed7cdfb356d1e72789ff17b99917000701c701c6dd02000501c70140fb21b9200cff07001a01c7018b010100000d03011207121e13181d160111000a078901108502000d832add098613d3ebf5dfe308f7c8a9f1ad06c6ced1f5a102fd988dfb8f01e4dba1fd8977e6d4ec9736baa6c8b920d69791ef0af287dba50a9e8fcaab07c5f1ffa503b4dac3b902c1fbaab701a198bde357e7ba8f2dffaad117e981ad0cc5d1b906eba8d103b3c9ab019198b97d85e756d1e727968317c0b57d000701af01c7e902000601af018f21b9200d8306001a01af018401000602e101852adf098613d6eea3aca508f8f7f8e5cb06c7cfb6b9b702fdd2d2f79901e4feb1e18f77f987e3d136c2d4fedf20db99b2b90af3dde6930a9fd8e39d08e9d8d48303b59dcbdf02f8c89c8101e1f890e7779fabf754000501b2019deba303000901b201f1fd8503000501b20191aedf56d1e7279c8517c4830c000701b201c8af02000501b201419921b9200d8507001901b201108102000502e101df02000d9d2af7098613fb8ac6c2bd0989b3abd8b306d3d8ecebbf0383918ec89101e8a3ef91d779d5eafd8937a7828aa72197b4b9b10b87e6e8bb0ab2c78df508f9f7ffab03bbc2afa702fdfdaab901e597ffef78fae9ff58000501af01dceccb03000901af01fafd9d03000601af01baa756d1e727e49d17efab0b000701af01cef702000b01af019d01001a01af01de01000504a9010da12afb098614818fa1dbc1098c92c9c0ef06d5dab5f3eb03848698c0a501e8ea8ed9e379fad0ebfd37b7def6f321a1b8fac50b8b92fe970ab5d9bfd908fcd2c6c703bcc8bff302fef0eced01e5dda7db799fb4ab55000501b201e7ace703000901b201fcbda103000601b201e6f356d1e727f0a117f6c70b000801b2018301000b01b201a101001a01b201d9010100000fd702000da32afd0986148491cfa883098dc298b58d06d6db9ab8810384c0ddbcaf01e98d9ebde97a8d83e3b737c08dad9921a6bb9b8f0b8ce989850ab7a2d8cb08fdffea9503bd8bc89902ffaace8701e5fffbd179b1d9c140b2a28b22ecccf566000801c80104fd9da304000501c80193fd9956d1e727f6a317fa950c000701c801d0c902000b01c801a301001a01c801d60102000014010348130101021612140c01010e14000701b7010fc902000dad2b87098614939db3a6cd0994b0a2faa306dbdf918cef0386e5b6a8e101eabcedb2877ae982b8d937e9f5bcd721bfc6be810b9597bfab0abf90d5850984e29c9b03bfdaf1d70381cbb48901e7ad9f9f7a8d93af40b2a28b2386edbb11c7f2830999bbdd0580fdad02c190a50194ecd756d1e72894ad188c9b0cb0a106dab703d3a701ea8f7ad1439b21b9200dad0b9309cd0983038101e701a5694d372321150f0b07050301130fc8010201b000310101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1427,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block1 (.nil))
      32 2603 0xf02170218081921030318070e040e0000000b0a1c1d15161504071203160c1f000501010707d10100000bdb29b509861dbabfa9f28d11d6a5ffc4bb0884a8c5cdd505f28cd596e902d6e2ecc4c701cdd4f4a9916bdd9eba8f30fbeaf7c11db0d9e1a709e5c8cb8d099a8b9fc307f6d0819d0388d98ac102d29ad5df01ebcf86a759000501e10143d2919323d9c6e312b9a7cb09d4f095058ce5c502d1aa9d0182c7c16b85b7239cdb21c49315919d09cdd305e3a90399f131000501e1013ac71ce7220bdb07001a01e101cd0101000020021a1512021a290711010c0c000000020813162c01042d0412040101010e24000a14c6010be729c109861dd8d6f1efa111e8b4918fc7088cc69f878905f891b0afed02d9c28aad8301cfa7d381b56ccbd086eb31ae81bda51dcee7a4e309efcd8ca109a3c2b4ef07fedfd6f1038bebbca502d4f59cfb01edc0bde357000601b90197b8ff23fe918f12cc9b9709dee3c9059282b902d483f10183cda56b85b723c0e721c49315a6f109d7bf05e3a9039d9530000601b901831ce7220be706001a01b901af0100051386010bf329cd09861df6eeb9ecb511fac2a2dad30894e3f8c0bd05fe968bc8f102dca1a895bf01d0fab1d9d96dba81d3c731e09883891decf4e89f09f9d1cdb509acf9ca9b0886efacc5038efdee8902d7cfe49701efb1f59f57000501bc0144dce0eb24a2dbbb12df8ee309e8d6fd05979fad02d6ddc50184d3896baed923e4f321c49315bcc509e1ab05e3a903a0b931000601bc01bf1ce7220bf306001a01bc019301010000128102000bfb29d509861e8afe94bfed1286cbd98cdb089aa2b491b50682999dd9c902de8bbc85e701d286f0e9f16e83cdb1af3281d1dca11e80fdeac70a80a9f8ed09b39eade3088ca4bafd03918a8fa102d9b6e8ff01f0d2efc760000601bc018afbb324bb8d8312ebdbeb09efa3f5059adda502d8c3fd0185aca172ebff23fcfb21c49315cafd27000701bc01a2d102000501bc013be71ce7220bfb07001901bc01128002000504b501e702000c8729e109861ea995dcbd811298d9ead7e708a2c08dcae906889df8f2cd02e0ead9eea301d3d9cfc2956ef1fefe8b32b3e8a2851e9f8bae830a8aaeba8109bcd5c38f0894b490d103949cc18502dc91b09b01f2c4a7835a000601bd01d0a39f24dfd7af12fecfb709f997a9059ffa9902db9dd10186b28573df9b24a18721c49315e0d127000701bd01a5f502000601bd01a31ce7220c8706001a01bd01e601000a0d98018d29e709861eb8a1c0bbcb12a1e0f3bdad08a6cefaa7c3068ba0a6bf8f02e29aa8e2c101d4c2feeea76fa997e4b932ccf3c4f71eae928fe10a8fb0dacb09c1b18de50898bbfbbb0395e5d9f702ddbed3e901f3bd82e156000501bc0145f2f79524f1fcc51388899d09fe918305a2c8d302dccabb0186f4f77498e924b38d21c49315ebbb28000701bc01a7c702000601bc01c11ce7220c8d06001a01bc01d901000505ee01d102000c9129eb09861ec2a9ade5a712a7e5ced6b108a9ae988fff068da1efc7bb02e38fb2dad501d5899eb6b36fcdfdd3ad32ddd0b1c31eb896d0f50a92dcf0a709c4c3bfc9089b96c2d70396ebeac302deb2969d01f48dbff55a000601bc018a84b924fe95a9138eafe10a81b7bf05a4a7cf02ddbdd70187a1c374bf9d24bf9121c49315f2d727000701bc01a8d302000601bc01d51ce7220c9106001a01bc01d001000505ee01c502000c9729f109861ed1b591e3f112b0ecd7bbf708adbd84ecd90690a49d93fd02e4bf81cef301d5f2cde2c5708596b9db32f6dbd4b51ec79db2d30a97df90f109c99f8a9f089f9eadc10398b583b502dfdfb9eb01f5869bd35a000601b901acd8af2590babf1397e9c70a86b19905a6f68902deeac10187e4b574f8eb24d19721c49315fdc10cb0a105e3a903aaa530000507a7013cf31ce7220c9707001a01b901c401000605ee019f29f909861ee5c4ecb7a912bcf68dedff08b2fbc0bdd10694a7afa4d502e6a995bf9b01d6ff8cf2dd70cee297c3339895adcd1edba6b4fb0a9eb7bca909cfc3ede708a4d3bbf9039ac1a4cd02e1c6bed301f6a795fb56000601bd01daf2f725a8ec8713a4b6cf0a8cfe9105aab48102e0d0f90188bdcd75c5d324e99f21c493168bf927000701bd01acbd02000601bd019b1ce7220c9f06001a01bd01b3010103000807aa01a329fd09861eefccd9e18512c2fae9878308b5dadea68d0696a8f8ad8102e79e9fb7af01d7c5acbae970f3c886b733a8f29a991ee5aaf68f0aa1e3d28509d2d69fcb08a7ae8395039bc7b59902e2ba818701f6f7d38f56000501bc0146f2809b25b584eb13aadd930a90a4cd05ac92fd02e1c4950188ea9975ec8724f5a321c49316939528000701bc01adc902000601bc01af1ce7220ca306001a01bc01ab01010000119d02000cab2a8509861f83dcb4b4bd12cf849fb98b08bb9999f785069aac8abdd902e988b3a7d701d8d1ebcb8171bd93e49f33caabf3b11ef9b3f8b70aa8bbfdbd09d8fb839308ace391cd039dd3d6b102e4a185ef01f898cdb760000601bc01a09ae325cdb6b313b7aa9b0a96f1c505afd0f502e3aacd0189c3b176b8ef258dab21c49316a1cd27000701bc01afe102000601bc01d71ce7220cab06001a01bc019c01020000119502000caf2a8909861f8de4a1de9912d588fad28f08bdf8b7dfc1069cadd3c68502e9fdbd9feb01d9988b938d71e1f9d39333db88dffd1f83b8b9cb0aabe8939909dc8db4f708afbdd8e9039ed9e6fd02e594c8a301f8e98acb60000501b90147b7a88725d9cf9713bdd0df0a9a988105b1aff102e49de90189effd76dfa32599af21c49316a8e90cb0a106dab703b0ed01ea8f7ad13deb1ce7220caf3d001901b901119401020000000cbd2a9709861fb0ffe0b09b12ea99b9e9dd08c7c5e08d9306a3b393a39f02ed97a084b101db8df9cfb772e2de97a93495cddc871fa6c89dd10ab7c2df9b09e78de39508b8fad28b03a2afa18702e8a8f0d901fb82e0d15e000601bc018896c52684a5f513d3d7cd0aa5ded305b7bca302e7b18b018b8c8770cab725c3bd21c49316c28b0a9e8505e3a9039bdd30000b01bc01bd01001a01bc01f90101000010f302000cc12a9b09861fbb87cdd9f712f09e9582e108caa4fdf5cf06a5b4dcabcb02ee8ca9fcc501dbd49997c37387c4869d34a6aac8d31fb0ccdee50abaeef4f709eaa094f908bbd599a703a3b5b1d302e99cb38d01fbd39de560000601bd019fa3e92690bed913d9fe910aa9858f05b99b9f02e8a4a7018bb8d370eec325cfc121c49316c9a70aa1a905e3a9039ce130000b01bd01c101001a01bd01f20102000001070081000cc72aa109861fca93b1d8c112f9a59de8a708ceb3ead2a906a8b789f88d02efbbf8f0e301dcbdc8c3d573bedceccb34bfb5ebc51fbfd3c0c30abff195c109eefbdfcf08bfdd849103a4fecac502eac9d6db01fccbf9c30189fdfff348c1f7df26a2e3ef13e3b7f70aadfee905bbe9d902e9d191018bfbc571a4d525e1c721c493148fa50aa69f05e3a9039ea701c9d169cf37df1ce7220cc70b9309cd0983038101e701a5694d372321150f0b070503011310e7010101c0003d0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1427,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 195 0xfdb0200050601d90100052101cb02080406040102071130180b210312070110050fc91600053101bb0100050601b70100050601ab0100052501a102690804071414042108020518140409070104030114050f9f020300000f99200005060191020100000f8b0700053501f5020808130d040850082501080d000516010200000eef0203043318182009060c010a0101010e050eed020300000eeb1e00050601e70100050601db0100050601cf0100050601c3020100000ebb02010900430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1427,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block3 (.nil))
      36 237 0x11c70200050601b70100051f01af02121e061d010c071b0110091806130e0511ad02030000119f0201000011972000050601fd0100050601f50100051f01eb021006120c030402031818100403020e0510e91400053701e70100053701df0218252e1a110304050c0205010c0502000010d50213020619300c050402011811130302060101120510d32c00052d01d10100050601c70100050601b701000521019702110b04103c0c300405010205020202021005109516000521018d0201000010870202181c080c09080202030b0d1703160110051085020300001085020100000fe102012a00450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1427,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block4 (.nil))
      35 199 0x13f9022a072d0f05071502030a05080c05131200053b0113e10200050601d50100050601cf0100050601bd02010000139b0700050601ff0100051d01f90205040c0d0a27161b1a1006010c0512f70203000012ef1800050601e90100050601df0100054501d10218010f081915020c330307010c0512cf0201010b1c211302011827020204040e0504000012b302073322020306020118180c0104060101100502000012950201000012834600050601e90100050601db0201000011d302010900450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1427,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 204 0xfdb0200050601d90100052101cb02150318380802070b012405020906010210050fc91600052b01bb0100050601b90100050601ab0100051f01a10212072623110103032e0204050c040e050f9f020300000f991a0005060193020100000f8b0700053101f70215044f0d0308180612090e020c050200000eef021e22140e0705023503030d010c050eed2600052b01eb0100050601e90100050601db0100051f01d1020f1e05040c190317021b280206010e050ecf020300000ec3020100000ebb02012200430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1427,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block6 (.nil))
      36 277 0x11c70200050601b70100051d01af02180b0d0e21120631020b06060c0511ad02030000119f0201000011971e00050601fd0100050601f50100052101eb02070a0706124304012606030106080308100510e91600054a01e70100056701e1021b1305180d0403010101310f010104010102120510df0203010318131d070e0317220a02040e0504000010d502090f09227b0308161a0801100c0510d33f00051d01d3021c0c051b1818130203180b0a010216010101120510d11800052701c70100050601b701000521019702772308061814010201181b040e010201100510951600051f018d020100001087020102020314043c654b0f16030c010e051085020300001085020100000fe102012800450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1427,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block7 (.nil))
      35 245 0x13fb021304022016272b01100708010c0513120005410113e10200050601d50100050601cf0100050601bd01000506019b0201000013810700052301fb0202010103010101610a0a3b090601411a0f10120512f71800052701f10100050601eb0100056401e1021b0b17012f191005030b060103010201100512df0203000012d10215032c01031f11020507060201020e0512cf023417011417020219070e0201020701080601120504000012b3020e0629193e020a040307010106010e0502000012970201000012856500050601e90201000011dd021f151a010b0a330c09040a0511db0203000011d502011e00450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block2 (.cons rankEight1155Head1229component_07Block5 (.cons rankEight1155Head1229component_07Block8 (.nil))))
      26 2332 0x149b0200101201149902010000148d02010a000913e8010b9528ef09861c8ab5f0d88310ecd3c3ceb50c84bbd4eeef07d4a5fbe9bb05cef196c4e702c6e1fecde901c487cbfbbf66d9a7e5a12ed7928b8f1c818aed8909ab83cf8308e389b8ad07c79fa2f302f6ade88f02c2b58bd101e0ced889668cbfa740bde8dd2284958d11cb85a5099b8efb04eea7cb02c1c9f37cbb8f6b98d121ca9521c4931492f309949d05e3a90386df0191000601bd01e91ce7230b9506001a01bd019501000604cc019928f309861c94bdde81df10f2d89ee7b90c88e3cceebb07d78599d1f705d0f2dfcd9302c7d788c5fd01c4cdebc3cb66fe8dd4952ee7eef7db1c8b8fae9d09aeafe4df08e69bea9107c9f9ea8f02f7b3f8db02c3a8ce8501e19f959d66b189d340d4f6812290adf111d1abe9099eb5b704f086c702c2bd8f7ce7db6bbf8521d69921c493149a8f0997c105e3a90387eb0190000501d20137fd1ce7230b9907001901d2011489010100000202090d5e04150104170a1100070ad00113f702000b9f28f909861ca3c9c280a910fbdfa7ccff0c8f9fc0eded07db9486aed105d3f58d99d502c986d7ba9b01c5b79aefdd67b5a6bac32f80fa9acd1c9a968ffb09b3b285a908eaf7b4e707ce81d4f902f8fd91cd02c4d5f1d301e297f0fb66e7f99540f7c9f722a2d38711dae5cf09a3af9104f2d58102c3e9f97daacd6bf8d321e89f21c49314a4f9099cb705e3a90389bd0195000601bd019b1ce7230b9f06001a01bd01f60100050f96010ba7298109861cb7d99cd3e11187e8ddff870c97efb0ed8507e0d2c1ffc905d7f89faaad02caf0ebaac301c6c3d9fff567fef298ab2fa2b3f3e51cae9f92a309ba8ab0e108f19c98af07d3b6e3b102fb89b2e502c6bcf6bb01e3b8eba367b18ded41a5e4bf22bb84cf11e7b2d709a9fc8904f692f902c5d0b17e83e56cc5bb2280a721c49314b3b109a2ff05e3a9038bd50191000601bd01c31ce7230ba706001a01bd01dd01000601bd01ab298509861cc1e189fdbd118dedb9988b0c9c97a8ecd107e3b1dfe88505d9f9e8b2d902cbe5f5a2d701c789f9c88168a3d8879f2fb390e0b11cb8a3d3b709bdb6c6bd08f4aeca9307d691aacd02fc8fc3b102c7b0b8ef01e489a8b767d5d89941bcf1e322c79db311edd99b09ada2c504f7f1f502c6c3cd7eb0b16cebef228cab21c49314bacd09a6a305e3a9038ce10190000601bd01d71ce7230bab06001a01bd01d101000601bd01ad298709861cc6e580d2ab1190efe6e4cd0c9eaba4ecb707e4e1aedca305dafaccf6ef02cca0ba9ee101c7ad89ac8768b68afed92fbbbf96d71cbda5f48109bf8cd1ab08f5f7e38507d7bece9b02fcd2cbd702c7ea9a8901e4b1c78167e7fdaf41c8b8b522cda9e511f0ecbd09aef5e304f8e1b302c6fd9b7ec6d76cff892292ad21c49314be9b09a7f505e3a9038da70190000601be01e11ce7230bad06001a01be01cb01000601be01b3298d09861cd5f0e4d0f51199f6efca930ca4e798ebe907e8f09bb8fd05ddfcfac3b102cdd08992ff01c896b8d89968eda3e5872fd4cab9c91cccacd5df09c48ef1f508fad3addb07dbc6b98502fe9be4c902c997bdd701e5aaa2df5c000501be0141eb8cab22dfcefb11faa6a309b3efbd04fbafed02c8aa857f89c96db8d722a4b321c49314c98509aceb05e3a9038ef930000501bf0138ff1ce7230bb307001a01bf01b901010000000bbf299909861cf488acce8911ac8581959f0cb1df80eacd07f18df4f2b105e481d5dcb502d0afa6fbbb01c9e997b0bd69dbd5b1e33086e0ffad1ceaba999b09ce93b38909848ac38707e3d68ed90381ae96ad02cbf284f301e79bda9b63000601c201b0b497238499a7128d99ef09bde2f10580cce102cb83d901808fad6eabf322c8bf21c49314ded909b6d705e3a903929d30000601c201bb1ce7230bbf06001901c20113970101000012fd02000bc929a309861d8d9bfdf6af11bb90e593e90cbcc2ece9cb07f7fbffb7c705e985ccb1a302d2d3ffe7ed01cb98e6a4db6ab7d4878530b0c98eeb1d83c5bc8d09d6c1e9af098bf8bfc107eab8c0df0383fdbfeb02ce92eaf501e8e4f38d67000601dc01ea95b123a2d7a1129cfa9909c683870584fa9702cda3df0180feeb6b85b722e6c921c49314f0df09bef105e3a90394fb30000601dc01ed1ce7230bc906001a01dc01fc01020000140601010101161a1709030d141e0d04050112180007068b0112f702000bcb29a509861d929ff4cb9d11be9392e0ab0cbed6e8e9b107f9abceabe505ea86b0f5b902d38ec4e3f701cbbbf688e16aca86febf30b8f7c5911d88c7dcd709d897f49d098dc1d8b307ebe5e4ad0384c0c89102cecccc8f01e98d91d761000501c20142f5dc8323a8e3d312a08dbb09c7d6a50585e9d502cdddad018195916b85b722eccb21c49314f4ad09c0c305e3a90395c131000501c20139f71ce7230bcb07001a01c201f601000501c201ed02000bcf29a909861d9ca7e1f4f911c497edf9af0cc2fee0e8fd07fc8aec94a105ec87f9fde502d483cedc8b01cc8295d0ed6aeeecedb330c9d4b1dd1d92cc9deb09dbc489f90990d48a9707eec0abc90385c6d8dd02cfc08ec301e9ddceeb60000601c2018ce9a723b4fcb712a6b3ff09cafce10587c8d102ced0c90181c1dd6b85b722f8cf21c49314fbc909c3e705e3a90396cd30000601c2018b1ce7230bcf06001a01c201ec0102000012e702000bd129ab09861da1abd8c9e711c79a9bc5f10cc592dce8e307fdbabb88bf05ed88dec1fb02d4be93d89501cca5a5b4f36b819fe4ed30d282e8831d97cebeb509dd9a94e709929da38907efedcf97038689e18302cff9efdd01ea85edb566000601c00198aff923bb88e912a9c7a109cccfff0588b88f02cf8a970181d8836b85b722fed121c49314ff9709c5b905e3a903979330000601c001951ce7230bd106001a01c001e6010200000107008112dd02000bd529af09861dabb3c5f3c311cd9ef6def5088099d8f0fb05ef8aa7caa702d5b39dd0a901ccebc4fcff6ba685d3e130e2dfd4cf1da1d2ffc909e0c6aac30995afd4ed07f2c896b303878ff1cf02d0edb29101ead6aac90189fdfff343afbd9d23c7a1cd12afede509cff6bb058a978b02cffdb3018284cf6b85b7238ad521c4931586b309c8dd05e3a903989f01c9d169cf3aa91ce7220bd50b9309cd0983038101e701a5694d372321150f0b070503011312dc010201c300310101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1423,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1869 0xfb102000dc52b9b098614b08fa283c909a1c18fbbe706e5afe0d6c3038b95dabecd01ed8d838bfb7c998de7e538b9fad28b21efc9caed0ba598c3cf0ace96a9a1099581c7c303c4dce38b038780c2c101eacd8ea77bbc9b8340d6b2dd23c5eee311d1dfa565000d01ac0196c28b56d1e728dcc518b7c30c000701ac01d9ef02000901ac01200dc503001a01ac01b0010200000fa702000dcd2ba3098609a6fdcf87bf06e9b1b9fcfb038cff9aad9501ee998fe7f37ce2bf91ed38dba8ab832283cbb3b50babeebbe70ad4b8ec89099ab6d5fb03c6e8a4830388e7c7a901ebd7ddff7c8595bb40fccea523daef9b11dc95ad64000e01be019b8356d1e728f4cd18c5fb0b000701be01dc8702000b01be01cd01001a01be01a6010005048b010315300218252106010a0a000705cd010f9f02000dd32ba9098609ab8afee0a106ecb2dcf9e5038eaeaaa08b01ef8299aced7d99c491b338f4aacddd2292cce1eb0bb0eef5f90ad992de97099ebec0e503c8b0f4dd038a94eaf701ecbfd9e17cbbf1a54199a2fb23eacfc511e3fdf35f000d01a50197dddd56d1e72986d318d0e50c000701a501ddd902000901a5011f0dd303001a01a5019e0100050ca0010dd92baf098609af98aeb98306efb3fff6cf038fddba938101efeba2f1e77dd0c990f9398dacf0b722a1ce90a10bb5efb08b0addecd0a537000601a801c9f9c5b70292e2c3a109000601a801b5f7d123faafef11ebe6b90b000e01a801a0b756d1e72998d918dbcf0b000701a801dfab02000b01a801d901001a01a80197010100000f9102000ddf2bb5098609b3a5de91e506f2b5a2f3b903918cca85f701f0d4acb6e17e87ce90bf39a6af939122b0cfbed70bbaefea9d0ae2c6c2b340000601a801cbc2969101ee8fd1a509000501a80141d2cca7248a909911f3ceff0c000d01a80198e39156d1e729aadf18e6b90c000701a801e0fd02000b01a801df01001901a8010f9002000508b601fb02000df12bc7098609bfcded9c8b06fbb98be9f7039599f9ded901f38fc985cf7facdd8f9139f1b5fb9f22ddd3c9f90bc9f198d30af0d498dd3a000601cd01d09c889f01f0c7c4cb09000601cd01a8caa924b9b197128b88d10b000e01cd01ab9f56d1e729e0f11986f70b000705d901e501000a078e011e0df103001a01cd01fa010200002001030a0e4812190401070a07120005038101010108040c180c05071302010101181c14011213000b02eb01f72bcd098606febaaee6e10396c989d1cf01f3f8d2cac97fe3e28ed73a8ab89df922ecd4f8af0bcef1d2e50af5ae8aeb30000601a001d1e4d8f901f1afc0ad09000601a001c59eff24c991c11292f1970b000d01a0019aedf956d1e729f2f71991e10c000701a001e7c502000b01a001f701001a01a001f301000502ec010dfb2bd109860780bb9bb9fd0397bde9c8f301f4bed8f8c5018088bae3db3a9b8f8ab522f6d5ecd30bd29ccef10af8bfac9f32000601cc01d2eab9b501f1f4e89909000601cc01d8ace324d3d1dd12988c9b0b000e01cc019ab556d1e729fefb1998fd0b000701cc01e8d102000b01cc01fb01001a01cc01ef01010000230403051918041418180a020704011910000000742e0618030d03051e0c040218010e28000a06ad010dfd2bd309860781bbd1e3cb0397f899c4c501f4e1dc8fc301809ae78e9d3aa3bac0d322fbd6a6e50bd3f28cf70afa87fcf932000601a001d3ada9d301f297bc8f09000501a00142e1f3d522ccbfb9129ad9dd0c000d01a0019bb0d356d1e72a84fd199ccb0eaaab06d88303e99715000a01a0010dfd02001a01a001ed0100050586010e892bdf09860787be97dd9f039ad6b9aab101f6b3ef99b7018188f18da93ad5bf86872399d983d10bddf3819b0b83bbe19532000601b501d6becb8701f3e7b3d309000601b5019b9d8122ea99d512aaaae90b000d01b5019cb68756d1e72aa98919b29f0c000701b501d0a902000901b5011d0e8903001a01b501df0101000020011b053c01050106240613030101011016000703d3010ed502000e932be90986039cfaa994cb01f7e2ff8cad0181e4cee1f33aff98959d23b2dba6ab0be69eb7b90b8ba6f4d7300006019d01d98cfc9d01f594d7a1090005019d0143caffbb2382fa9712b7aeb30c000d019d019da59d56d1e72ac79319c4a50c0007019d01d2f302000b019d019301001a019d01d4010200000ec902000e9f2bf50986039fd8c8fab701f9b59296a10182d2d8e0ff3bb19cdad123d0de83970bf09fabdd0b94dad8f3350006019401dc9e9dd101f6e4cee509000601940184a8e723a0d4b30700110194019eaad156d1e72aeb9f19d9f90c0007019401d5ff0200090194011c0e9f03001a019401c801020000000ea72bfd098601fac19ef29901839c8a8b873bd2cab3c923e4dfebdf0bf6f5a3f50b9afd9bdb07c397b88903dea9dec901f7ef9ebd0189ccbeef44aac4af23b4bb9b11c1cbbf099695a10495db8f02c09d89019f83c956d1e72b83a719e8b10cb0a106d88303d88701e9bb7aa5439b21ad1b0ea70b8f09cd0983038101e701a5694d372321150f0b07050301130ebf0101019700330101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1423,1,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block10 (.nil))
      30 2759 0x50e0529070f390c0704010a0b040e0f000711af0110f102000cc72a9d09861fbee98afdd512f2bf86cbb308cba8a5f3dd06a69582999102eeb88cd19f01dbeebae3f97395a4f1a734accaf9a91fb4acfbff0abc8efed509ebb6ccfb08bfdd849103a3e7c4a902eac9d6db01fbf1a8ff5b000601b901c1f7df2695869b13e3b7f70aadfee905b9eecd02e9d191018bc9a971a4d525e1c721000701b901a69f02000501b901a701000b01b901c701001a01b901f001000605e301c92a9f09861fc3eb9acddb12f5c0a9c89d08ccd7b5e6d306a795b8c2df02eef2bcccf101dc91bdfaf773a7d19be934b4f6afc71fb9adb6910abde4bcdb09ecff9dd508c18aa7df03a4aab4c702eb83b7f501fc99b99156000601b701cdbeb1269b90b513e6cb990aafd28705badde302ea8adf018bdfc771b6db25e7c921000701b701a7f105e3a9039ee908000b05e201c901001a01b701ed010005079601e702000ccd2aa309861fcdefb9ede712fbc2efc1f108cfb5d5ccbf06a996a595fb02efe79cc49501dcd7c4a8f373cca9f0ed34c5cd9c831fc3aeaab50ac18fb8e709f090bf8946000601b801a5b0958301fce9d9b509000501b80148e4cbd526a7a4e913ecf1dd0ab2f8c305bcbc8f02eafdfb018c8c8371dae725f3cd22000701b801ab9505e3a9039fed08000b01b801cd01001a01b801e6010203000601b801000cd32aa909861fdcf5e8ddf91384c6d8b8af08d3c385a5a106ac97c892e502f196acb78b01ddc0cdeded7483aef0b334decfbedd1fd2afd8eb0ac68ff2f909f4eab19744000601bb01a6f8e5dd01fde289eb09000601bb01879fcb26b9c3b713f6abc30ab7f29d05bf89d102ecaae5018ccedd7290f92685d321000701bb01b08b02000501bb01b301000b01bb01d301001a01bb01db010100000107008110d902000cd52aab09861fe1f7f8adff1387c7fbb59908d4f295989706ad97febcb302f1d0dcb2dd01dde3d184eb7495db9af534e6faf4fb1fd7b092fd0ac7e5b0ff09f6b381f150000602ec01a7bbd5fb01fe8a99fd0189ccbeef4992e69d26bfcdd113f9bee50ab9c5bb05bff8e702ece4b3018ce4fb72a2ff268bd530000701b801b1dd05e3a903a1f508000901b801210cd503001a01b801d8010006049d01db2ab109861ff0fea79e911390cbe4abd708d8ffc4f0f906b099a1b99d02f2ffeca5d301deccdac9e574cce09abb34fffd97d51fe6b1c1b30acce5eb9109fb8cf3ff08cda1e89d03a984a6d502ef8ba2df01dca0aeb973f5c4dd409b94e724b79c61000a0bbe01e29cdb03000505c5018da7d56adf83269ddb21b88f1488890ab6d305e3a903a3bb01c9d169cf37cb1ce7220cdb24001a01b401cd0100050493010ce52abb0986208a88f5aeaf139fd2939be908dfeb94afc706b59bb189a302f5a3dc8fed01dffbeabcdb75a8bdef8535a9d6a6eb1fffb3e48d0ad591a1af0a82f887c143000601b101abd2d7eb04000601b1019ea5968504000901b101a9dfc703000501b101dbc8a703aac4c1018e96eb7ae5e156d1e726bbe5178aa317000701b101bfcf02000501b1013ff921ad210ce507001a01b101bd010005048e019d02000cf92acf098613bddef0fc8d08edc2b3ace306bf9fd0a9af02f9ebbbe4a101e2da8aa2c776dff9989935fd88c59720b1b8a9c10ae5e88deb0a92ceaec540000601ae01b0efba9704000701ae019cdb9903000901ae01ce9ce303000501ae01e688c303afdfc5018ff5977ca5e556d1e726f7f917aeaf17000701ae01c58b02000601ae01dd21ad200cf906001a01ae019c0100050bba010cff2ad5098613c6e2d9f2cb08f1cfe385c506c2a0f3a69902fb9acbd79701e3c393e7c17796fe97df36968ae7f120c0b9d7f70aeae8c7fd0a97a8a0d307c397b88903b2b88af102c187e88301a0e6fcdf57c7f9bb2deeeaa517d995c50cc191ad06e99be503b1a7d30190b7f17cdf6f000504930189ff17b99905000701af01c6dd02000501af0140fb21ad200cff07001a01af01930100050bbb010d832ad9098613cce59fec9f08f4ae82ebb106c4a1dff9b502fc8fabcebb01e4899a95bd77bbd6ece336a6e1d4ad20cabacc9b0aee93c4890a9ab9c28708e8abb0b503b3bdebad02f88ebae701e1d5bcf176e2a8f555000501b20198cb9503000a01b2019d8302000601b201e4ad56d1e727968317c0b50b000701b201c7e902000601b2018f21ad200d8306001a01b2018d01010000108b02000d852adb098613cfe6c2e98908f5dd92dea706c5a296a38302fcc9dbca8d01e4ac9dacbb77ce8397a536af8d8acb20cfbb86ad0aefe9828f0a9c8292e108e9d8d48303b480dbcb02f8c89c8101e1f890e776f4c7c35e000501b2019deba303000901b201f1fd8503000501b20190facb56d1e7279c8517c4830c000701b201c8af02000501b201419921ad200d8507001901b201108a02000504c701e702000d9d2af3098613f3f5e6c381098692d1c1af06d1a7a296ab0382869b95e501e7d0c3c0a379aa9795bd37939695b3218bc0c0850b83eaead70aaee9db9908f9f7ffab03baa39eb302fdfdaab901e597ffef78cfb6eb58000501e301dceccb03000901e301fafd9d03000601e30185b356d1e727e49d17efab0b000701e301cef702000b01e3019d01001a01e301e6010200000602070006010101182c035b1104030531160314000000081b0d12062d0101011813051003020101021223000a06fb010da12af7098613f9f8acbcd50988f0f1a79b06d3a88ee9c70382fafb8d8901e896c9ee9f79ceefeac137a3ed81ef2195c1b4a90b8795e6e30ab1fafccd08fcd2c6c703bba8feef02fef0eced01e5dda7db78f3f48755000501b201e7ace703000901b201fcbda103000601b201b1ef56d1e727f0a117f6c70b000801b2018301000b01b201a101001a01b201e1010100000fdf02000da32af9098613fcf9cfb9bf098aa0819a9106d4a8c593950383b5ab88db01e8b9cd859d79e19c958337ac98b88d219ac1eebb0b88eba4e90ab3c3cda708fdffea9503bbebef8d02ffaace8701e5fffbd1798692d5409b94e722ecccf566000801b20104fd9da304000501b20193c88d56d1e727f6a317fa950c000701b201d0c902000b01b201a301001a01b201de01000501b201d102000dad2b830986148bfffea9d109918bd0d8df06d9aad4e39b0385d99af2f501e9e8dcf8937abcf9e9cd37d5f1c7a321b3c491950b9196db870abbaee0e90984e29c9b03bebaa0a30381cbb48901e7ad9f9f79e1abdb409b94e72386edbb11c1cbbf64000501b20180fdad03000501b20194b7a356d1e72894ad188c9b0c000701b201d3a702000601b2019b21ad200dad06001a01b201d0010200000fc102000db92b8f0986149e87d096cd0999a6b08aa306dfad9adcef0388b7bad8e101ebbaf082877bab83e8d93887f68cd721d1c6ee810b9b97cfab0ac4e2c585098cf1f1ef03c1cbc1d70384a5fba501e8fd96e37acee3af409d89b123a6ae8f11c28e996a000501af0185bdb903000601af01bcd756d1e728b8b918a1ef0b000701af01d6cb02000601af019d21ad200db906001a01af01c001020000000dbb2b91098614a188f393b7099ad5bffd9906e0add186bd0388f1ead4b301ebddf399857bbdb0939b3890a1c2f521d6c7a8930b9ced8db10ac6ab95df098e9f95bd03c28eb1f50384dfdcbf01e99fead97ae181fd40a6d0a323abce9d11c4dbdb099695a105869dbb02c09d890195d2f556d1e728bebb18a5bd0cb0a106d88303d79101e9bb7aa543a721ad200dbb0b8f09cd0983038101e701a5694d372321150f0b07050301130fbd010101b200390101000100
      (by decide) ⟨803, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1423,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block11 (.nil))
      25 1981 0xbfb29d109861e8098b99bf112808ed5c3f70897a9c9e4d9068084f1ebfd02dd8dedf6f301d1bbc1fac56ddc90a1db31efd8ecb51df69bdad309fcdec8f109afeed29f088ca4bafd038ffa9bb502d9b6e8ff01effcc3d358000601bc018afbb324ae82bf12ebdbeb09efa3f50598ee8902d8c3fd0184fcb572ebff23fcfb21b88f15cafd27000701bc01a2d102000501bc013be71ce7220bfb07001901bc01128b0101000011f102000c8729dd09861e9ea596fc95129296a7b0f3089fc4a9969d068687b7e5d102dfec8ddcdf01d38dd584b96eca9aa0e732a1ddb1e91e949eb7bf0a86dfbd9509b9a2b6bb0894b490d103938bbce902dc91b09b01f1eda4bf61000601b901d0a39f24d2bfdb12fecfb709f997a9059e898d02db9dd1018681e973df9b24a18721b88f15e0d127000701b901a5f502000601b901a31ce7220c8706001a01b901f001020000000c8d29e309861eadabc5eca7129b9a90a7b108a3d1d8eeff068988dae2bb02e19b9dcfd501d3f6dec9b36f819fa0ad32badfd4c31ea39fe5f50a8bdff7a709bdfca8c90898bbfbbb0394d48dc302ddbed3e901f2e5d4f55d000501ce0145f2f79524e4dea91388899d09fe918305a0d6cf02dccabb0186c4c37498e924b38d21b88f15ebbb28000701ce01a7c702000601ce01c11ce7220c8d06001a01ce01e30101000015040d50071821030a040a10000703a20111db02000c9129e709861eb7afe58cb312a19cd6a18508a6aff8d4eb068b89c7b5d702e28ffdc6f901d4bce4f7af6fa5f7f5b132cbb6c0ff1eada0da990a8f8af3b309c18dc9fd089b96c2d70395d9edff02deb2969d01f3b5f5995b000601bc018a84b924f0f2dd138eafe10a81b7bf05a2b4fb02ddbdd70186f0ff74bf9d24bf9121b88f15f2d70cb0a105e3a903a8d330000507fc013cd51ce7220c9107001a01bc01da0102000011cf02000c9729ed09861ec6b693fcc512aaa0bf97c308aabda8adcd068e8aeab2c102e3bf8db9ef01d5a5eebca96fdcfcf4f732e4b8e3d91ebca288cf0a948badc509c5e7bc8b089f9eadc10397a2bed902dfdfb9eb01f4aea5cf60000601e901acd8af258391ab1397e9c70a86b19905a582bd02deeac10187b3d974f8eb24d19721b88f15fdc127000701e901aaa502000501e9013cf31ce7220c9707001a01e901ce010200001e15330f04300903040404020101010110000000040c041505030b3d090f180e0a0127000606bc010704d90100000c9f29f509861edabed2bcdd12b6a5cb8aeb08aff9e7f9a506928cc3d8f902e5a8cda8b701d6b1fb98a170a6ae9eff3385e6bcd11ed0a3f1970a9ae1a5dd09cc89fef308a4d3bbf90399adffd102e1c6bed301f5cee69759000601b901daf2f7259bba9313a4b6cf0a8cfe9105a8bf9502e0d0f901888cd175c5d324e99f21b88f168bf927000701b901acbd02000601b9019b1ce7220c9f06001a01b901bd01000606b801a329f909861ee4c2f1dce912bca89184bf08b2d887df9106948db0ac9502e69dad9fdb01d6f881c69d70cb86f4833396bda98d1edaa4e5bb0a9e8ca1e909cf9ba0a708a7ae8395039ab3e08d02e2ba818701f69f86bb56000501e10146f2809b25a7cec713aadd930a90a4cd05aa9dc102e1c4950188b98d75ec8724f5a321b88f16939528000701e101adc902000601e101af1ce7220ca306001a01e101b50101000002350e023a010a0203020a0000000f101d0a0e15031602181701050110031024000b039e01ab2a8109861ef8cbb09d8112c8ad9cf7e708b894c7aae906988f89d2cd02e886ed8ea301d8848ea2957194b89e8b33b7eb82851eeea6ce830aa4e29a8109d5bde38f08ace391cd039cbfa18502e4a185ef01f7bfc78356000601bd01a09ae325bff7af13b7aa9b0a96f1c505adda9902e3aacd0189928576b8ef258dab21b88f16a1cd0cb0a106d88303afe101e9bb7aa53dd71ce7220cab3c001a01bd01a50101000001070081000caf2a8509861f82cfcfbd8d12ceafe2f1bb08baf2e790d5069a8ff6a5e902e8fbcd85c701d8ca94d09171b990f38f33c8c1eec11ef8a7c2a70aa88d968d09d8cf84c308afbdd8e9039dc581c102e594c8a301f88fe7a761000501e10147b7a88725cc8be313bdd0df0a9a988105afb8c502e49de90189bec16fcc8d2599af21b88f16a8e90a92c705e3a903988f31000b01e101af01001a01e1019d0101000003042b0d03040532040909010c000000080708010a020c180c23012e18030e24000a02f9010cbd2a9309861fa5debcedb712e3b8d7dba108c4bcd6b58f06a192f2c98b02ec949ce78501dabfaaf18372b9c79cdd3482f1ea931f9baad9a50ab3e3c8b709e3cbb9b908b8fad28b03a199939302e8a8f0d901faa8d8a557000601b9018896c525f6d39913d3d7cd0aa5ded305b5c2df02e7b18b018ada9370cab725c3bd21b88f16c28b0a9e8505e3a9039bdd30000b01b901bd01001901b901118302000501b9010cc12a9709861fafe2dc8dc312e9bb9dd4f508c79af69afb06a393df9ca702ed88fcdea901db85b19eff72de9ff1e13493c8d6cf1fa5abcdc90ab78ec4c309e6dcdaed08bbd599a703a29ef3cf02e99cb38d01faf8f8c90189ccbeef489fa3e92682e7cd13d9fe910aa9858f05b7a18b02e8a4a7018b86cf70eec325cfc121b88f16c9a70aa1a905e3a9039ce101c9d169cf37cb1ce7220cc10b8f09cd0983038101e701a5694d372321150f0b070503011310fb010101b6002f0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1423,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block12 (.nil))
      23 1914 0x140401180926010c05020218030e0a191011000b01e801b3298909861ccbcc86da991193e0eab68f0ca0b2f0cb9d07e6898dbbc105dbf5ce928502ccd8af93eb01c7cecfbf8d68c7d4a7932fc3bdcbfd1cc28badcb09c0d98f9908f7b7f8f707dbc6b98502fd92d2fd02c997bdd701e4d7fecb5c000501e80141eb8cab22d3939711faa6a309b3efbd04f9cbf102c8aa857edbfd6db8d722a4b321b88f14c98509aceb05e3a9038ef930000501e80138ff1ce7230bb307001a01e801c5010100001d0a0b1b2a04020b0e0c0b0e0204030310000000060e0e0c051f160e0c180e0b0c26000b01d701bf299509861ce9d8e4babd11a5e8bca38b0cada686bdd107eea3eced8505e1f8948bd902cfb6cef9d701c9a0e2c98169b5dea69f2ff5c291b11ce08e8ab709cada83bd0980ebdd9307e3d68ed90380a3f4b102cbf284f301e6c8dfb75c000601d701b0b49722f7d0b3128d99ef09bde2f104fee6f502cb83d97fe1b16eabf322c8bf21b88f14ded909b6d705e3a903929d2f000601d801bb1ce7230bbf06001a01d801a30101000003150501841f02030e0a0a0d01160314000c0ba901c9299f09861d82e3b2cadb11b4eeeb939d0cb88683b2a707f58fbcabd305e6faa3dbdf02d1dabee3f101cacff2bbf76a91bbfae9309f9ba0c71cf990ad9109d385b9db0988d6f0d507eab8c0df0382f2a5c702ce92eaf501e891b0915c000601c601ea95b1239683b5129cfa9909c68387058392e302cda3df0180d0c76adf8322e6c921b88f14f0df09bef105e3a90394fb30000601c601ed1ce7230bc906001a01c601870101000001070081138302000bcb29a109861d87e5c29ae111b7f08e90870cba999cb08507f6becc9ec905e7fada85ad02d294eedfc301caf2f5d2f56aa3e8a5ab30a7c6d6e51cfe90e7a309d4daf7e1098a9fc1af07ebe5e4ad0383b595e502cecccc8f01e8b9c0a36a000501ed0142f5dc83239c8dcf12a08dbb09c7d6a5058481f902cdddad0180e6e56adf8322eccb21b88f14f4ad09c0c305e3a90395c131000501ed0139f71ce7230bcb07001901ed0113820102000006120c07053f04041625030c0c0000000301040a0d0118186014041404120603030d0501142b000b07f601cf29a509861d91e9e1baed11bdf2d489db0cbebfceabc107f99cec84b505e9fbc6d8c902d389ced6e701cbb8fc80f16ac8c0faaf30b89dc3a11d8891dbc709d885f3ed098db0e2e307eec0abc90384baf6a102cfc08ec301e989e0c75c000601c2018ce9a723a8a28312a6b3ff09cafce10585e0a502ced0c9018193a16adf8322f8cf21b88f14fbc909c3e705e3a90396cd30000601c2018b1ce7230bcf06001a01c201f70101000012f302000bd129a709861d96ebf18af311c0f3f786c50cc0d2e7a99f07facbfbf7ab05eafbfd829702d3c3fed2b901cbdbff97ef6adaeda4f130c0c8f9bf1d8d9295d909d9dbb1f3098ef9b3bd07efedcf970384fde6bf02cff9efdd01e9b1f0d966000601b90198aff923aeac9d12a9c7a109cccfff0586cfbb02cf8a970181a9bf6adf8322fed121b88f14ff9709c5b905e3a903979330000601b901951ce7230bd106001a01b901f201020000000bd529ab09861da0f090aaff11c6f6bd809907fdaa9bdd9705ecfce9d5b302d4b8dec9dd01cca285c5eb6affc5f9f530d19fe5fb1d979389fd09dd86adff09928ad4f107f2c896b3038683c6fb02d0edb29101ea8290fd5d000601d201afbd9d23bac0d112afede509cff6bb0588ade702cffdb30181d5fb6adf83238ad521b88f1586b309c8dd05e3a903989f30000601d201a91ce7220bd506001a01d201e7010100000a1925160218130419020809050113000803a40112d902000bdb29b109861daff6bf9b9111cffaa5f6d70881b7cbb5f905effe8cd29d02d5e7eebcd301cd8b8f8ae56bb6caf9bb30eaa288d51da694b8b309e286e8910996e4c6ff07f6d0819d0387cc97d502d29ad5df01eafac1b35b000501bc0143d2919323ccdf9f12b9a7cb09d4f095058afba902d1aa9d018298d56adf83239cdb21b88f15919d09cdd305e3a90399f131000501bc013ac71ce7220bdb07001a01bc01d80102000012bb02000be729bd09861dce839cfbb511e281f7e3d30889d2aae7bd05f680d2cbf102d8c68ea2bf01cedda294d96ca4d4f8c7319ca6ce891dc497959f09ec87dcb509a098ab9b07fedfd6f1038addb98902d4f59cfb01eceba29f60000601e70197b8ff23f19cbb12cc9b9709dee3c9059096ad02d483f101839e896adf8323c0e721b88f15a6f109d7bf05e3a9039d9530000601e701831ce7220be706001a01e701ba010200000a0d170417010e0a1502010a0819050d0b01120000000401050e013916022d06090a01020e2a000a01c0010bf329c909861dec8ffadbd911f489c9d0cf0891ed8a998105fc8398c5c502dba4ae88ab01d0afb59ecd6d92def7d331ceab93bd1de299f28b09f688d0d909a9cc8fb70886efacc5038deedabd02d7cfe49701eedc838b0189ccbeef44dce0eb2495d9d712df8ee309e8d6fd0595b1b102d6ddc50184a3bd6baed923e4f321b88f15bcc509e1ab05e3a903a0b901c9d169cf3bbf1ce7220bf30b8f09cd0983038101e701a5694d372321150f0b0705030113129d010101b600250101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1423,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0xfe3020511032c100a0101181805020a04030110050200000fe11a00050601d30100050601c30100050601bf0100050601b30100050601a90100052301a1021508011e180f12080718080903010201170212050f9f020300000f99020100000f932400050601fd0100052201f5020615041305180908060118110b09040301020101141700052001f10100052001ef02220a0103181701210f18070c05031201010212050200000ee11b00052101d7020d0807200c1c090f180c0309070b060110050ed5020300000ec9020100000ec102012400430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1423,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block14 (.nil))
      36 238 0x11d10200053101c1021101011915031206542102011811070c0b02120511bf02261a010612130227051407050c0504000011b90201000011a9020e02011817240b01240603040d040701100502000011a102120624123c2109070805119f0203000011850205021b1205117d290a050f050c0502000010ff7100051f01f302210f0c0816060c1536050b0203010e0510f11400052901ef0100050601e90100050601dd0100051d01db02510411020d23070a010202040c0510d90203000010d11800050601bf01000506019f01000506019501000506018f02010000108d020100000fe902010f00450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1423,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block15 (.nil))
      35 278 0x14870200052101ed020e031f18230607150306060c0b010904100513eb1600052101e10201000013db02062a051a110631040d02120005010101100513d90500051501c902032a010c0a23141f09100a0513c71000053501a7026c060630180f0202051106190d01050203011205020000138b026b06150a18160e040107061218130501100513890203000013853600051a01fb021d0a300a0e0c2c0401010a0d00074101f50100050601eb0100052101db02060f151e13040d070202011107180217100512d90203000012bd0201000012a10215041b2d020c06182c0407010c05020000128d3600050601f30100050601e50201000011dd021310010c0c150f0c2808180207100e0511db02031c00450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1423,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 229 0xfe30204020d0b19040c0f0f01010831100e050200000fe11800050601d30100050601c30100050601c10100050601b30100050601a90100052101a1027217010618170111030430090301040810050f9f020300000f9b020100000f932200050601fd0100052001f7021c11011307301302032d020103060b030101121500051e01f10100055201ef020b0109134f191809060203010101010110050200000ee3020414131d0d0407140417010707030402010112050ee13000051701d7020910231b03071830090e01010c050ed5020300000ecb020100000ec302012000430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1423,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block17 (.nil))
      36 322 0x11d10200053301c1021c0a2302011602170132080403040301100511bf02080210200e0230300207030401060101100504000011b90201000011a9021c13011818180c09030c1606080207010e01120502000011a1021f010b084501050101181a021001010101011205119f020300001187020c0d072710260101012f01090d790005018b0102000010ff0500052101f502133104082d010119061b070302021000056d01f10100052501f10100050601e90100053a01df02050404010911187613031408131e0e0510dd1400051b01db0210020e2a101401030a0e110702140102100510d91600052d01d10100050601bf01000506019f020100001097020e0a0701070d17110c18370906010101100510951c00051901910217041523090811061911071302040e05108f02030000108d020100000fe902012200450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1423,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block18 (.nil))
      35 312 0x14870200052101ef0218161a22070403181503050504020504100513eb1600052301e10201000013db02190402260a01061a0e010117011a0e070101120513d91e00051501cb021805190f19192b1311030a0513c71000053301a702161919060b0601151d020506020601011005020000138b020706013004443a05091817010210050210051389020300001387020c450801100719071b0608010c0513854500053701fb020c023e02150b0d0b1a07010f0c0f00053f01f70100050601eb0100051d01dd02115b03020909071a090902050c0512d90203000012bf0201000012a10212062f100917012f0406010d01010e05020000128f3400050601f30100050601e70201000011df020a530c160445021960010a0511dd02080e02082819130202012d03090c0301100511db02052d00450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1409,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2014 0x10700810fcd02000dc52b8d09861496baeabba70995ec998fa906dce8f8e98d0387a488afe301eae2b89cd57afcdab3cb37f2eef4c521c4f5dfc30b96fccac10ac0e7facf099581c7c303c0a2d3c5038780c2c101eacd8ea77aa0dccd4084f9d323c5eee311bbc48b69000e01af0184c556d1e728dcc518b7c30b000701af01d9ef02000b01af01c501001a01af01cc01000510bd010dcd2b95098614a2b0e1d2ff099ba1e6c8d106e0e5cb9bd503898ba2989b01ebed94c1dd7bc5afa8c33893f2cccd21d8deadfb0b9dca8fa90ac782cae7099ab6d5fb03c2abc3cd0388e7c7a901ebd7ddff7ae8fb9540aae58b23daef9b11c5ed8361000d01af0195dccd56d1e728f4cd18c5fb0c000701af01c0ed02000901af01200dcd03001a01af01c10100080cd001000dd32b9b098614aba99b84e1099faa80d3cf06e3e38981cb038ab8d5c6c501ecd599ddc37bfbef809d38acd5aed321e7cce8e50ba2c4a2f70acbd6c6f93e0006048001c3f297d3028f91a70800060cc20140c795d523eacfc511cdcbdd0c000e01ac019ed356d1e72986d318d0e50b000701ac01c2b302000501ac01378521831f0dd307001a01ac01b901000506f501b302000dd92ba1098609a3b29adecd06e6e0c6e7c1038be688f4ef01edbd9ef9a97cb2aed7f738c5b890d921f6bba3cf0ba7beb6c50ad0aac38b09a2c6abcf03c5b8ebd9038bc28ec501eda7d5c37bd5a98140e3c69f21f3b0e511d5aab75e000d01ac0196e0d956d1e72998d918dbcf0c000701ac01dfab02000b01ac01d901001a01ac01b201000501ac01ab02000ddf2ba7098609a7bab4e9cb06e9de84cdb7038d93bca39901eea5a4958f7ce8eeafd138de9af2df2285a9deb90bacb8ca930ad4febf9d09a6ce96b903c6ffbfdf038cefb29301ee8fd1a57c8bbff740fff6e922829df311dd89915e000d01a70197a2df56d1e729aadf18e6b90c000702f801e0fd02000901a7011f0ddf03001a01a701aa010200000f9502000df12bb9098609b3d3838ac506f2d6bdff9903919bd6ae9701f0ddb3e8c17e8cadb6df39a8c398f122b1f58ef70bbba784fd0ae2fab3d340000601d001cbd3bbf101f0c7c4cb7dae84d941d588c722aee59d11f4a59f19000d01d10198e8f156d1e729e0f11986f70e98a506cfcd03e5f315000b01d101f101001a01d10194010200001a180f0316081005031719020d0a0e000000100316012312011005020118181107011028000a05d6010df72bbf098609b7db9d95c306f5d3fbe58f0392c989dcc101f1c5b984a77ec2ed8eb939c1a5faf722c0e3c9e10bc0a198cb0ae7ceafe537000601a501cd9a8ff701f1afc0ad09000501a50141f1b99122bdd2ab11fc83f90c000e01a501aaf756d1e729f2f71991e10b000701a501cbd702000b01a501f701001a01a5018d01000509a1010dfb2bc3098609bab683f29706f7d2a4feb30393bcd6d0dd01f28ae796eb7ee797c8f539d1e7e6fb22cad7f0fd0bc3c7faff0aeadbd7f137000701a8019ec7fb01f1f4e89908000601a80184aeed22c7c5df128198b50b000e01a801d6fb56d1e729fefb1998fd0b000701a801ccdb02000b01a801fb01001a01a80189010100000f8702000dfd2bc5098609bbe3b7a0c106f8d1b9cb850393f6bd8aeb01f2adbea08d7ef9ace69339da88dcfd22cfd284cb0bc59bac990aeca2abf740000601bc01cee0e3fd01f297bc8f09000601bc018de9db22ccbfb91283e2d30b000d01bc0199ecfd56d1e72a84fd199ccb0c000701bc01cd9d02000901bc011e0dfd03001901bc010f86010200001e0612220c08080b010103181515040101011219000801cb01f902000e892bd1098606feccb596f10396d1a3e7bf01f3fdc8d7d97fe6ac95c73a8bcea18922edaefa9f0bcf8fd3b50af5caa49b34000601c801d1ee8c8901f3e7b3d309000601c801c6caef22ea99d51293a0870b000d01c8019af18956d1e72aa98919b29f0c000701c801d0a902000b01c8018901001a01c801f801020000550101031d0d01050302060a010101011000000012212d410603080d01010a24000a04f7010e932bdb09860783c89c968b0398f2a48a8501f5aafc86830180c196a7dd3ab4f2ef93238691dca50bd7b0c9b70afdabc8b932000601a101d4b9989301f594d7a109000501a10142f5f1952382fa9712a0939d0c000d01a1019bdf9356d1e72ac79319c4a50c000701a101d2f302000901a1011d0e9303001a01a101ed01010000010700810ee102000e9f2be70986039bcd8ae6d901f6fb86bdcf0181ae95d7913ae6b8b39f23a3eed1f90be1a4f0d30b86d3c0dd390006019d01d7c6c09f01f6e4cee5090006019d01aed2a923a0d4b3070011019d019ce39f56d1e72aeb9f19d9f90c0007019d01d5ff02000b019d019f01001a019d01e0010200000ed902000ea72bef0986039db4a4cf9101f885e2e2d70181f6eacc893b87bc8ba723b7d7a0b10be7f2b5bb0b8cee90f507b9dabee703d9cfb0a701f7ef9ebd01889f9ba143d4bde123b4bb9b5100110192019dbba756d1e72b83a719e8b10c0007019201d8870200090192011c0ea703001a019201d801020000000eb72bff098601838894b5f93bc9c3bbb723dfa8bda10bf58dbf8b0b99a3b1a509e296b5a103dde190b703a0dce78b01cce0bdf371d3bf833fcaa6a91cf39d8711abc4d1098acecf0490bb8102bd89e7019eebb756d1e72bb3b71a85a10cb0a106cfcd03dc9701e795798b439b21831b0eb70b8109cd0983038101e701a5694d372321150f0b07050301130ec70101019500370101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1409,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block20 (.nil))
      31 2738 0x119302000cc72a8f09861f979583bfdb12dad9b5a69d08c0bff5a8d3069e9de78cdf02eaead1e2f101d9d9cad4f77284a181e933ead4e9c71f8ce68c910aaef7aedb09df84cbd508bfdd8491039fd6eec702eac9d6db01f9b48f9101889f9ba148c1f7df25e4feb513e3b7f70aadfee905b2ffe302e9d191018a99c771a4d525e1c7218e8116d4910188000801b701b501000601b701e32183220cc706001a01b7019201000501b7018f02000cc92a9109861f9c90eabef512ddd6f38c9308c1eda8d6fd069f9cfbd9b102eba4b89cff01d9fca1de997296b69f8733f2f5dfc91f91e09fdf0ab0cadff509e0cb9fdb08c18aa7df03a0998ac950000701b701afa98d03000901b701d9e6fd03000501b701cceeb3039f8edb018aafc978d8f556d1e725e7c916d7df17000701b701b7fb02000501b7013eed2183210cc907001a01b7018e01020000118702000ccd2a9509861fa688b8bda912e3d1eed7ff08c4c88fb3d106a19ba4f2d502ec9885919b01dac1cff0dd72bae0d9c33483b7cbcd1f9bd4c6fb0ab3f1c2a909e3d8c7e708c3e4eefb03a19dc2cd56000601b701b2e88aa104000901b701e183d103000501b701cefb9f03a092e7018adbcd78ffa956d1e725f3cd16defb17000701b701b98702000601b701812183210ccd06001901b701118602000501b701fd02000cd32a9b09861fb4fbedbaf712eccaa889e108c8d0a9becf06a498e2d8cb02edc5b8bfc501dba9d58cc372f1a0b19d349c9aadd31faac381e50ab8ebd5f709e8acc3f908c7ecd9e503a2e496d350000701b701bd9bff03000901b701ebeecf03000501b701d28ec103a1d8f9018b9dd379b8f756d1e72685d316e9e517000701b701bad902000601b7019f2183210cd306001a01b701fc0102000010f902000cd52a9d09861fb9f7d4ba9112efc7e5efd708c9fddcecf906a597f7a59d02edff9ef9d301dbccac95e57383b5cebb34a4bba3d51fafbd95b30ababf879109e9f397ff08c999fdb303a3a6b2d556000601b401b3d9ccc904000901b401efbcf903000501b401d394f703a29aff018bb3d579cc9156d1e7268bd516edb317000701b401bb9f02000601b401a92183210cd506001a01b401f801000602fd01db2aa309861fc8eb89b7df12f8c09fa1b908ce85f6f7f706a895b58b9302efacd2a7fd01dcb4b1b1cb73b9f5a69534bd9e85db1fbeabd09d0abfb99adf09eec7949142000601c901a4ed86db04000601c901b4aedea704000801c90116faa7f704000501c901d6a89903a3e191018bf5db7a85df56d1e7269ddb16f89d17000701c901bcf102000601c901c72183210cdb06001a01c901ed01010000100d3b2b0d04081305190a1000070ba60110dd02000ce52aad09861fe1d68cb3e11387b3d49f8708d4e8f7dfc906ad919c8aad02f1cdd2cac301dde1e4dff57494dfb8ab34e6c2d3e51fd78eb2a30ac7da90e109f6a8b8af07b9dabee703a7b892e502bdf3bfcd019ea5968556d9d7952db5898b178cafc90cb1b18306dbc8a703a6abaf018ce3e57ae5e156d1e726bbe5178aa30183000701af01bfcf02000501af013ff92183210ce507001a01af01060cd3010cf92ac1098613a59abe9aa308e2aef9aeed06b788ea88e102f68fd38fcf01e0bccbbcc975cab3dcd735b98beff92088d3f6af0ad89bfce50a85eb80eb08e1c8feaf03acceaaf902f5edd4e501e0a899a374f2baa13fcaa6a921feaacf5d000901b301edbcf903000501b3018ebff956d1e726f7f917aeaf0c000701b301c58b02000601b301dd2183200cf906001a01b301bb01010300070498010cff2ac7098613ae92f7cc8508e6b793b9eb06ba86a7eed702f7bd86bdf901e1a4d0d8af7680f3b4b135d1eed1ff2097c2b1990add9690b30a8abefcfd08e5d0e99903ae94feff02f79af8b301e190958575a8d19755000501af018e8af903000901af01efdcff03000601af0181ff56d1e72789ff17b9990b000701af01c6dd02000501af0140fb2183200cff07001a01af01b10100050ba0010d832acb098613b48df397f108e991fa96bf06bc84d187fb02f8b0d3b29501e1e9feeaf376a59deeed35e2b0be8320a1b6d8b50ae0bcf2e70a8dcca58908e8abb0b503af99b78302f88ebae701e1d5bcf175cce0bb55000501b60198cb9503000a01b6019d8302000601b601ae8356d1e727968317c0b50b000701b601c7e902000601b6018f2183200d8306001a01b601ab010103000601b60110a902000d852acd098613b78bb0fde708eabfadc4e906bd83e5d4cd02f8eab9eca301e28cd5f49576b7b38c8b35ead1b48520a6b0ec830ae290a4810a8f92f98f08e9d8d48303afdbd38502f8c89c8101e1f890e775dee88d59000501b3019deba303000901b301f1fd8503000501b3018fc48556d1e7279c8517c4830c000701b301c8af02000501b30141992183200d8507001a01b301a80102000001070081000d9d2ae5098613daed96c4ef08fae095f0e106c8f9dceca502fea087a5cb01e5aceae3ad7891b1eaf336cddcbc9d20e1ead7ab0af5f8f2b90aa1e2e9d708f9f7ffab03b5f6a39d02fdfdaab901e597ffef77b7c3e55f000501b201dceccb03000901b201fafd9d03000601b201cc9d56d1e727e49d17efab0b000701b201cef702000601b201912183200d9d06001901b2011083010100000fff02000da12ae9098613e0e89290db08fdbafccdb506caf88685c902ff93d499e701e5f298f5f178b5dca5af36de9ea8a120ebdefec70af99fd4ed0aa4f091e308fcd2c6c703b6fadba102fef0eced01e5dda7db77dbd3895f000501af01e7ace703000901af01fcbda103000501af0191f8a156d1e727f0a117f6c70c000801af018301000601af01a52183200da106001a01af01fe01000604a701a32aeb098613e3e5cff6d108fee8affbdf06cbf79ad29b02ffcdbad3f501e694efff9378c7f1c2cd36e6bf9ea320f0d992950afaf386870aa6b6e5e908fdffea9503b7bcf7a302ffaace8701e5fffbd177eddadb3fcaa6a922ecccf511abc4d160000502f801fd9da303000601c6018ea356d1e727f6a317fa950b000701c601d0c902000601c601af2183200da306001a01c601fb01010000150f480c091b1804100102020c1200070498010fed02000dad2af5098613f2d984f49f0985cbb0e3b106d0f381d1b50381eebaf6bb01e7c2a3adbd79a2dbd4e3378fe3ecad2189bbf49b0b8393fc890aae988a870984e29c9b03ba8883ad0381cbb48901e7ad9f9f78c880f53fcaa6a92386edbb11abc4d1098acecf0580fdad6d000501b20192fcad56d1e72894ad188c9b0c000701b201d3a702000501b20142e12183200dad07001a01b201ec010200000fdd02000db92b8109861484c9f7d7e3098ddbe4f9ad06d6edfd9da10384c9a1d38f01e992ade5897a8fdb849737c1a9b0b921a798e9ef0b8d88a3a50ab7c082ab098cf1f1ef03bd95abb90384a5fba501e8fd96e379b4aee13fcc98bf23a6ae8f11ac86d76a000e01af0180b956d1e728b8b918a1ef0b000701af01d6cb02000b01af01b901001a01af01dc01020000000dbb2b8309861487c7b5bdd9098f8998a7d706d7ed91e9f3038583888d9d01e9b584eeab7aa1f0a1b537c9caa6bb21ac92fdbd0b8edbd4bf0ab986d6b1098e9f95bd03bdd7c7bb0384dfdcbf01e99fead979c6b6b33fd5d3ad23abce9d11aed0f5098acecf0490bb8102bd89e7019496bb56d1e728bebb18a5bd0cb0a106cfcd03d79101e795798b37852183200dbb0b8109cd0983038101e701a5694d372321150f0b07050301130fd9010101b2003b0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1409,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block21 (.nil))
      32 2603 0xbd5299d09861cfc8494ed9111b0e8f2f4d70cb59488f7f507f3a485d7f905e5cdd0fc9d02d18c81f2d301caa0e7c4e569f8e6ffbb309480a2d51cf2b3aeb309d0e6ba910986c994ff07f2c896b3038298b1d502d0edb29101e7dbb7b35e000601bf01afbd9d238ded9f12afede509cff6bb0581fda902cffdb30180b2d569d8cd238ad5218e811586b309c8dd2a000511f1019f01000601bf01a91ce7230bd506001a01bf019101000505f0010bdb29a309861d8af7c9eadf11b9e1aca6b90cbbc5c49bbb07f7ac9fe2f705e8cb8ee29302d2b9b5a0fd01cb88ece0cb6aafa6d79530ace384db1d81a1e99d09d5e0cddf098b9d919107f6d0819d0383df85db02d29ad5df01e8d2d09d5d000501bc0143d29193239ff4f112b9a7cb09d4f0950584c7c702d1aa9d0180f4db69d8cd239cdb218e8115919d09cdd305e3a90399f131000501bc013ac71ce7230bdb07001901bc01138102000505ea01e302000be729af09861da8deb3e5fb11cbd29f89fd07ffbcd3f8f305eec68aadff02d5949bfdd101ccd8f798976b9ca686c930dea8c8e71d9efedef109dfd4f4fb0994c589b507fedfd6f10386ecade702d4f59cfb01eac181f15a000601bc0197b8ff23c4849512cc9b9709dee3c90589dc8302d483f10181f8e76ac2b523c0e7218e8115a6f109d7bf05e3a9039d9530000601bc01831ce7220be706001a01bc01e20102000012c502000bf329bb09861dc6c59de19711ddc391edc10887cd888eef05f4c185f9eb02d7ef82daa501cea981cfe36c89a5b5fd318fee8cf31dbcdbd4c509e9c99c97099ded81d90886efacc50389f9d5f302d7cfe49701ecafb3c560000501b90144dce0eb23e893b912df8ee309e8d6fd058ef0bf02d6ddc50182fcf36baed923e4f3218e8115bcc509e1ab05e3a903a0b93100050bfe013bbf1ce7220bf307001a01b901c401000504ae010bfb29c309861ddab4b9ddff11e9b9898599088d82d5c89705f8bdd8acb302d9d69cc2dd01cfb3ddf4eb6cd1faaaf531b0f1e4fb1dd0c4a2fd09f096e0ff09a487d1f1088ca4bafd038c82c5fb02d9b6e8ff01edcea9fd57000601b9018afbb324809dd112ebdbeb09efa3f50592a8e702d8c3fd0183d4fb72ebff23fcfb218e8115cafd27000701b901a2d102000501b9013be71ce7220bfb07001a01b901b10100050f90010c8729cf09861df89ba3d99b11fba9fbe8dd08959389de9305feb8d3f89f02dcb1839fb101d183e8acb76dbef9daa931e2b7a9871deea198d109fa8b889b09adafca950894b490d1038f8fee8702dc91b09b01efbcdbd157000601bc01d0a39f24a4acf512fecfb709f997a90597bda302db9dd10184d98773df9b24a187218e8115e0d127000701bc01a5f502000601bc01a31ce7220c8706001a01bc019501010000128902000c8d29d509861e878ed8d6e91284a2b59abf08999ba3e9910681b691de9502dddeb6cddb01d1ebedc89d6df5b9b28331fb9a8b8d1dfd8fd3bb09ff859be909b283c6a70898bbfbbb0390d6c28d02ddbed3e901f0b3f4bb60000501b90145f2f79524b6b4c71388899d09fe9183059a87c102dccabb01859b8d7498e924b38d218e8115ebbb28000701b901a7c702000601b901c11ce7220c8d06001901b901128801020000000c9129d909861e9186a6d59d128a9db0e6ab089bf68ac5e50683b4baf7b902ded283c1f701d2b19bdae16e99e3ecbf328bdbf7911e8783fad70a82abfe9d09b590eeb3089b96c2d70391dafa9102deb2969d01f183afd75e000601bc018a84b924c2b9d3138eafe10a81b7bf059be3d502ddbdd70185c79174bf9d24bf91218e8115f2d727000701bc01a8d302000601bc01d51ce7220c9106001a01bc01ff010005039f01f302000c9729df09861e9ff9dbd2eb129395ea988d089ffea4d0e30686b1f8ddaf02dfffb6f0a101d399a0f6c76ed0a3c49932a4bed9971e95f2b5c10a87a691eb09b9e4eac5089f9eadc10393a1ce9702dfdfb9eb01f1fac8c15a000601e301acd8af24d4c1a51397e9c70a86b199059eadf302deeac10186899774f8eb24d197218e8115fdc127000701e301aaa502000501e3013cf31ce7220c9707001a01e301f201020000100c21171b1e130206040a010112000512011d060c170e0a08060c07041930010e0f000a0983010c9f29e709861eb3e8f7cfd3129f8be1afe508a5b3f28a8b068aaecb8ff702e1e6d0d8d901d4a3fd9bcf6f98f8b99132c5c2b19f1ea9db83f90a8df3d6d309bfffbadd08a4d3bbf90395aabe9f02e1c6bed301f399bef957000601bc01daf2f724eccbbd13a4b6cf0a8cfe9105a1e69b02e0d0f90186e19f75c5d324e99f218e81168bf927000701bc01acbd02000601bc019b1ce7220c9f06001a01bc01e10101000011d902000ca329eb09861ebde0c5ce8712a586dcfbd108a88ed8e6df068cacf4a99b02e2da9dccf501d4e9abae936fbda2f3cd32d6849da31eb3cfab950a919ab98709c38ce2e908a7ae83950396aef6a302e2ba818701f3e8fa9560000501bc0146f2809b24f8d0c913aadd930a90a4cd05a3c2af02e1c49501878da375ec8724f5a3218e81169395280007068701adc90200050687013daf1ce7220ca307001a01bc01d801000501bc01c902000cab29f309861ed1cfe1caef12b0fcd493a908adc4a6a0870690a9c6dbe302e4c1b7b5ad01d5f487d39b7085f7e8c532f787f5ab1ec7b7f9cd0a97e7fdef09c9a7b38108ace391cd0398b7e6ab02e4a185ef01f587f0cd5a000601bc01a09ae32590dae113b7aa9b0a96f1c505a6fad702e3aacd0187e5ab6fa881258dab218e8116a1cd0a8fa305e3a903978b30000b01bc01ab01001a01bc01c80102000011c102000caf29f709861edbc7afc9a312b6f7cfdf9508b09f8cfcdb0692a7eff58702e5b584a9c901d6b9b5e5df70aaa2a3813387c9e1af1ed1aca0e90a9b8ee0a309ccb4db8d08afbdd8e90399bc9eaf02e594c8a301f5d7abe960000501d20147b7a887259cdfed13bdd0df0a9a988105a8d6eb02e49de9018891af6fcc8d2599af218e8116a8e90a92c705e3a903988f31000b01d201af01001a01d201c0010200000a022b2011040102120a131501040e14000702fe0111a502000cbd2a8509861efeaa80c3d912cbe680a8cf08b9dcf4c1810699a2808dc502e8c9d1c0ab01d8ac97a6cd71a9b6efd333c1b09bbd1ef483aa8b0aa6d6b8d909d7a3a7b708b8fad28b039d8be2bd02e8a8f0d901f7edbb8b5b000601bd018896c525c6f1d713d3d7cd0aa5ded305aed9b102e7b18b0189abbd70cab725c3bd218e8116c28b0a9e8505e3a9039bdd01c9d169cf37851ce7220cbd3c001a01bd01a40102000001070081000cc12a8909861f88a1cec28d12d1e0fbf4bb08bcb7db9dd5069ba0a9a6e902e9bd9eb4c701d8f1c5b99171cde1aa8f33d1f287c11efdf7d1a70aa9fd9b8d09dab0cfc308bbd599a7039e909ac102e99cb38d01f8bcf6a701889f9ba1489fa3e925d2f6e313d9fe910aa9858f05b0b5c502e8a4a70189d7c170eec325cfc1218e8116c9a70cb0a106cfcd03b5e301e795798b3ec52183220cc10b8109cd0983038101e701a5694d372321150f0b0705030113119d010101c0003d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1409,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block22 (.nil))
      27 2415 0xb9328db09861bd88ece87b710cebbfbd1a10beef3fcf0f307c6c9e6df8f05c4e9a99b8b03faa6d4a5d102c298ccf58501c1a8ae938365a1aabadd2e83c1ec931bcef4a7a5099aa6e2b708d3adbfb907c5f1ffa502f18f959302c1fbaab701ddbca6a564d5cbcb40b2a28b21c7999911c7f2830999bbdd04e5ccdf02c190a57adc936b85b721c493218e81148fa50992cb0192000501c3019901000601c301df1ce7240b9306001a01c301d901000601c3019528dd09861bdd8ab586d110d1b9b9b7970bf184bba7b507c7f79a8db905c5e8bde7dd03fb81beb7e702c2d2b3af9301c1cb859ca565b3bfd7fb2e8be2e2951bd3eebaf3099bfa93d108d4f493bf07c79fa2f302f1d1b19502c2b58bd101dde483f364e7d39d40bde8dd21cd9bdf11cb85a5099b8efb04e6bae902c1c9f37af2956b98d121ca95218e811492f309949d05e3a90386df0196000601c301e91ce7240b9506001a01c301d301000603b0019928e109861be78283858510d7b4b583830bf5a5b894b907cad280ea8d05c7e6e7818103fcb792dc9302c3c680a3af01c290b3aee965d7ea92b72e9ca4ce991bdde2e28f099fa0f68508d881bbcb07c9f9ea8f02f2d5e99902c3a8ce8501deb3bf8f658be2c140d4f68121d9a0eb11d1abe9099eb5b704e896fd02c2bd8f7b9e996bbf8521d699218e81149a8f0997c105e3a90387eb0196000501ed0137fd1ce7240b9907001a01ed01c501010000070c0f1431010118260501010201011400050ea2011101081603161a031005161a0c02070201011213000b0cb4019f28e709861bf5f5b882d310e0aceeb4e50bfbd6f3b7ff07ceda9af58b05cae4a4e6f702c4f3b3d1d901c2f8b8cacf668ea9ea912eb587b09f1becd19cf909a49b89d308dcd5b7dd07ce81d4f902f49cbd9f02c4d5f1d301dfaad7f965c1f9b740f7c9f721eba8bd11dae5cf09a3af9104eae19b02c3e9f97be09f6bf8d321e89f218e8114a4f9099cb705e3a90389bd0190000601be019b1ce7230b9f06001a01be01b101000601be01a728ef09861c89e4d3ffbb10eca2e5ccbd0c8498ed928707d48fe8aeb305cee0f799bf02c6dacdba9101c48394efd766d6fedf892ed68b88a71c80b9ebb109aae8cebb08e2f087f507d3b6e3b102f6a5ada702c6bcf6bb01e0c9ceb15c000601be01a5e4bf2283b2d511e7b2d709a9fc8904ee99c302c5d0b17cb8a76cc5bb2280a7218e8114b3b109a2ff05e3a9038bd52f000601be01c31ce7230ba706001a01be01970100050ce4010bab28f309861c93dca1fdef10f29de198a90c88b9e9ff8b07d6eacf8b8705d0dfa0b2e302c7ce9aaead01c4c8c3829b66fba999c52ee6ccf4ab1c8aae92cd09ae8fb0ef08e5fdb08107d691aacd02f7a9e5ab02c7b0b8ef01e19989cd5d000601c101bcf1e3228fb7e111edd99b09ada2c504eff5d702c6c3cd7ce4ab6cebef228cab218e8114bacd09a6a305e3a9038ce12f000601c101d71ce7230bab06001a01c1018b01010000148502000bad28f509861c98d888fd8910f59b9efe9f0c8acaa8b5cd07d89882b9b105d1deb4ffb502c88880e8bb01c4eb9a8bbd678dbeb6e32eeeedeaad1c8fa8a69b09afe2e28908e7c4848707d7bece9b02f7ec81ad02c7ea9a8901e1c0e79b66000601c501c8b8b52295baa711f0ecbd09aef5e304f0e3e102c6fd9b7cfaad6cff892292ad218e8114be9b09a7f505e3a9038da72f000601c501e11ce7230bad06001901c501148402000504c70107008113f302000bb328fb09861ca7cbbdfad710fe93d8b0810c90fbe3d99307dca09cc4af05d4dbf2e5ab02c9b5b496e501c5d39fa7a367c3fe8ebd2f87d0ccb31c9e96e18509b4dcf5d708ec98809907dbc6b98502f9b2d5b302c997bdd701e2b8808564000501c10141eb8cab22a7c1f911faa6a309b3efbd04f3adff02c8aa857dbcb36db8d722a4b3218e8114c98509aceb05e3a9038ef930000501c10138ff1ce7230bb307001a01c101f201000501c101cf02000bbf298709861cc5b2a7f5f3119084cb93c50c9ddedaa09f07e4b0d0daab05dad6eeb19702cc909af3b901c7a3a9deef68b0fdbdf12fb99690bf1cbbf3d6d909bed19cf308f5bff8bd07e3d68ed902fcbffdbf02cbf284f301e4a6b1d960000601c101b0b49722cbd19d128d99ef09bde2f104f8c2bb02cb83d97ec0bf69d8cd22c8bf218e8114ded909b6d705e3a903929d2f000601c101bb1ce7230bbf06001a01c101ce0102000013b302000bc9299109861cde9daaf1f5119ef88091930ca8b192b0e907eb93d1c1fd05dfd2d5b0b102ceb19b95ff01c8d0dd8d99698be7d0872fe2badec91cd4d6b8df09c6f292f508fda19cdb07eab8c0df02ff8b89c902ce92eaf501e5ed85df66000601db01ea95b122e9ddfb129cfa9909c6838704fce8ed02cda3df7faec969d8cd22e6c9218e8114f0df09bef105e3a90394fb2f000601db01ed1ce7230bc906001a01db01b2010200000118300b0802021504130403070a030101011218000701d70113ad02000bcb299309861ce39991f18f11a1f5bdf7890caac1d0e7ab07ecc184f0a705e0d1e9fd8302ceeb81d08d01c8f3b496bb699dfceda52feadbd4cb1cd9d0ccad09c8c5c48f08fee7f0e107ebe5e4ad02ffcda5cb02cecccc8f01e694e3ad61000501d60142f5dc8322efe0c112a08dbb09c7d6a504fdd6f702cdddad7fc4cb69d8cd22eccb218e8114f4ad09c0c305e3a90395c130000501d60139f71ce7230bcb07001a01d601ac0102000006020c0c390e14101907020101020e14000b01ec01cf299709861ced90dfefc311a7f0b9c2f50caee2cdd4af07ef9bebccfb05e2d09396a702cfdecec4a901c9b8e2a8ff69c2a7a7e12ffb9dc0cf1ce3c4f3c909cbeca6c30981f598ed07eec0abc90380d1ddcf02cfc08ec301e6e49ec95c000601ec018ce9a722fbe5cd12a6b3ff09cafce104ffb38b02ced0c97ff0cf69d8cd22f8cf218e8114fbc909c3e705e3a90396cd2f000601ed018b1ce7230bcf06001a01ed01a101010000090d0212061c2b010a0e15030c010b011000000014070405111e012a05190a1808030202102a000a01c6010bd1299909861cf28cc6eedd11aaedf7a8eb0cb0f38c8af107f0c99efba505e3cfa7e2f902d098b4feb701c9dbb9b2a169d4bcc4ff3083beb6d11ce8bf879709cdbfd7dd0983bbecf307efedcf97038193f9d102cff9efdd01e78bfc9701889f9ba14398aff92381e89312a9c7a109cccfff0580a19502cf8a97018086d169d8cd22fed1218e8114ff9709c5b905e3a903979301c9d169cf3a951ce7230bd10b8109cd0983038101e701a5694d372321150f0b0705030113139b010101bc002d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1409,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 220 0xffd0200052101ef020b0a03170128110d01330a050501010110050fed1600052301df0100050601db0100051d01cf021502072e10150204012d18040c050fcd020300000fc31800050601bb0100050601b50100050601ad0100050601970100051c018f020e07332d020a0a0515030a02010c0e050200000f8b020100000f891d00054c01fb021836661f111a0a0b01010a050ef91000053101ef02040101311e060704011813050d04040410050200000ee302030303190828150324100d0403010e050ee1020300000edb020100000ec902013a00430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1409,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block24 (.nil))
      36 193 0x11e3021b17020b060d1112040330050e020301100502000011db1a00050601cb0100050601c30100051d01a70213041a0c0329281b120201010c0511a502030000119f1800050601950100050601910201000011890700050601ff0100050601fb0100050601f10100051f01df02140108031c0c0c140426221503010e0510dd1400052b01bd0100050601b30100050601ad0100051f01ab021504032f071d0a021108240a01020e0510a902030000108502010000108102012200450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1409,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block25 (.nil))
      35 168 0x149b02000506018f0201000014890700050601f50100050601d10100050601b50100054e01af02060a3e0a071013051902140101010e0513ad1400051701a502081a1104030629190c0b13070c0513a302030000139f0201030316023907010724170101040404100502000013950201000013853600050601e50100050601c70100050601b501000506019901000506018b0201000012810201000011f502010f00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1409,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 276 0xffd0200051f01ef023c18042018070a073009020402080e050fed1400051d01df0100056a01dd02140305231e1004072e0f04080c050fdb1200051b01cf020f050507040b371801013b060202030110050fcd1600051901c502040e060e0a2305081829060f0a010e050fc31400051901bd021d1a04270515031107040a0603020e050fbb020300000fb51a00050601ad0100050601970100051c0191020a2501041826220202050805020f00063b010f8b020100000f890800054c01fb02140501232511191a0d04040501020e050ef91400052d01f1020711083801041b1b0105070503010e050200000ee3020d010101550b1818051101020c050ee1020300000edb020100000ecb02013600430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1409,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block27 (.nil))
      36 275 0x11e5020710080d0a0106230202032a0f0706120005580102000011dd020502110514141c07182808010c0511db1600052701cb0100050601c30100053e01a902130c19181816020a0916030301090f01100511a51600051d01a1020e0b18340a07010101180c0b010a0c0101011205119f0203000011951e000506019102010000118b0700050601ff0100050601fb0100050601f10100051d01df0246132f1901030f0c1d0211010c0510dd1200052101bf0100052101b502130215140b0129050101291404030401100510b31600051d01af0201000010ab02052c470114041505090109040c0510a918000519018702090402020a1112761d022d1804010e05108502030000108102011c00450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1409,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block28 (.nil))
      35 181 0x149d02000506018f0201000014890700051d01f7020911160215021d142a0608110c0513f51200052301d30100050601b70100054a01b1020c0c12080f471a09070203040c0513ad1200051901a5020609095a0c1210010601021105010e0513a302030000139f02021910030d080818300306100c0502000013950201000013853400050601e50100050601c90100050601b501000506019901000506018b0201000012830201000011f502010f00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block30 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons rankEight1155Head1229component_07Block9 (.cons rankEight1155Head1229component_07Block13 (.cons rankEight1155Head1229component_07Block16 (.cons rankEight1155Head1229component_07Block19 (.nil))))))
      21 1308 0x14af02000b1c019b01000e1c0114ad0200050601a702010000149902010000000c000b0696019328e909861bfbaa8cd9b910e3ccbae8ef0bfdffe0efbd07d0978f8ce105cbeee8f8a502c5b2afd9cb01c39e9ccfad66a28efef32ebe86e89d1bf2848bab09a681aeb908deadedd707c5f1ffa502f4e4cf9d02c1fbaab701dfd5fcab65d5cfe540b2a28b21f1eff711c7f2830999bbdd04ebd99102c190a57bf89d6b85b721c49321b88f148fa50992cb018a000501bd019901000601bd01df1ce7230b9306001a01bd01a90100060696019528eb09861c80ac9ca9bf10e6cddde5d90c8092f9ed9b07d1c69effd705ccef9fa1f302c5ecdfd59d01c3c19fe6ab66b4bba9b52ec6b29ebb1bf784c5bd09a7d6ecbf08dff6beb107c79fa2f302f5a7bfbb02c2b58bd101dffe8cbd65e7eeb340bde8dd21f7fa9111cb85a5099b8efb04ecc8a702c1c9f37c8ebb6b98d121ca9521b88f1492f309949d05e3a90386df0190000601c001e91ce7230b9506001a01c001a301010000149702000b9928ef09861c8ab0bbc9cb10ecd0a3dfad0c84b9abe8d707d4a4bee5c305cef08bf58f02c6e1bfccc101c487a694a766d993feb92ed7898af71c8185b9e109ab81e8cb08e387dfe507c9f9ea8f02f6ad9ff702c3a8ce8501e0ceace1668cabcf40d4f68122848ec511d1abe9099eb5b704eea6d302c2bd8f7cbaf76bbf8521d69921b88f149a8f0997c105e3a90387eb019a000501c00137fd1ce7230b9907001a01c0019601020000148302000b9f28f509861c99b6eab9dd10f5d48cd5eb0c8af2f6e1f107d8b1eebea505d1f1aef1f902c890cfbfb701c4f0afd9a1679098fdff2ef08badd11c9086e89709b082a2dd08e7e1d1f307ce81d4f902f7f5f0d102c4d5f1d301e1c6dd9766c387b940f7c9f72296ad9311dae5cf09a3af9104f0f49502c3e9f97cfdd16bf8d321e89f21b88f14a4f9099cb705e3a90389bd019a000601d9019b1ce7230b9f06001901d9011482010200000401040201010114040909060e641d19300118000c039601a728fd09861cadbfa8f9f51181d998c9930c93bfdad8e907ddeeae89fd05d5f38898b102c9fa8fadff01c5fcbcb59967d9caa8872f91b986c91ca488d0df09b6d89af508ee8494db07d3b6e3b102fa81b1c902c6bcf6bb01e2e79ddf678c81f141a5e4bf22aed5fb11e7b2d709a9fc8904f4b0ed02c5d0b17dd6c96cc5bb2280a721b88f14b3b109a2ff05e3a9038bd50190000601bd01c31ce7230ba706001a01bd01e90100050396010bab298109861cb7c3c89a811187dbdec2e70c97e68cd4a507e0cccdefe905d7f3f4ebcd02caeeefa5a301c6c2c2e39567fea2fd8b2fa28ff3851cae89c58309ba83978108f195b68f07d691aacd02fb87928502c7b0b8ef01e3b7be8367b0bf8d41bcf1e322baeaaf11edd99b09ada2c504f68f9902c6c3cd7e83856cebef228cab21b88f14bacd09a6a305e3a9038ce10191000601d901d71ce7230bab06001a01d901dd010100006a09051404090e01181817070210120401021218000a01c4010bad298309861cbcc5d7ea87118add81bfd10c99f9a5d28307e1fbdde2df05d8f4ab959b02cba99fa0f501c6e5c5fa936890cfa7cd2faabba9a31cb389ff9509bbd8d58708f2de86e907d7bece9b02fbca82a302c7ea9a8901e3dfce9567c2dddb41c8b8b522c0f4c911f0ecbd09aef5e304f6feaf02c6fd9b7e99a36cff892292ad21b88f14be9b09a7f505e3a9038da701c9d169cf38e11ce7230bad0b8f09cd0983038101e701a5694d372321150f0b070503011313d7010101ba00250101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1399,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 1625 0xfc702000dd92b97098614a1dcc7dfa5099afbc3c2cb06e0c9c2cab70388fec1969901ebe5c0da8f7bc1ae8ad1389289a7df21d7d2b1b90b9d9bbb930ac6d6de9d09a2c6abcf03c29cf4df038bc28ec501eda7d5c37ae4fcf740a8d9e921f3b0e511c5a49165000d01a70195d7df56d1e72998d918dbcf0c000701a701c3f902000901a701200dd903001a01a701c601000501a701bf02000ddf2b9d0986099f808583dd06e3c4a5e991038aaad7819f01eccce7b3f97bf7bca1a738aad5c9a921e6b3abff0ba2918ed50acba6bcfb3a000601a701c3e294a901ee8fd1a57b9ae2d140c4f0cf22829df311ccfbe719000d01a8019699a956d1e729aadf18e6b90c000701a801c5bf02000b01a801df01001a01a801be01000501a801a902000df12baf098609ab8dc9c79306ecb4cfc59f038eaf98c2b101ef82dbc1b77d99e6e5a938f4baae872292d69bd10bb0f2899b0ad995d9953a000601a801c8b1f38701f0c7c4cb09000601a80199b58122aee59d11e482e90b000d01a80197de8756d1e729e0f11986f70c000701a801ca9102000b01a801f101001a01a801a8010200000fa102000df72bb5098609af928b88a506efafb2e3f9038fdbaeadb701efea829ba17dcff4fbff398d86cfd122a1b796970bb5e7dcdd0adde5b7f340000601ac01c9f792d101f1afc0ad09000601ac01b5cbe722bdd2ab11ebdabf0b000e01ac019fd156d1e729f2f71991e10b000701ac01cbd702000b01ac01f701001a01ac01a001020000010700810f9d02000dfb2bb9098609b1eab6deb106f1abf4f8b50390ce929fbb01f0aef1acbd7df3feb5e3399db9bbad22aba2bd9b0bb98bbf890ae0eff78744000601a501cafad2ad01f1f4e89909000601a501c8b0ab22c7c5df11f0eaa30b000e01a501cbad56d1e729fefb1998fd0b000701a501ccdb02000501a50136d320e51e0dfb07001a01a5019c01000506ff010dfd2bbb098609b396ccc9b706f2aa9682d3039187c498bd01f0d1a8f58b7e868392d539a5d2f19b22b09890dd0bbaddb09f0ae2b596d137000601c901cbbcb29b01f297bc8f09000501c90141d1e2cd22ccbfb911f3b2950c000d01c90198e19b56d1e72a84fd199ccb0c000701c901cd9d02000901c9011e0dfd03001a01c9019901000504b7011c0c2c14013101030a030402040e000000160201030203391c0501290918010e20000b02ed01892bc7098606f89fdcc0870393dfefeec901f29ff6a8df7ef29fc08139d6ebb4af22cdda85e90bc4c8d7a30aebd4d48d30000601a201cec6f1af01f3e7b3d309000601a2018a909922ea99d51282e1c10b000d01a20199e4af56d1e72aa98919b29f0c000701a201d0a902000b01a2018901001a01a2018b010100000f8102000e932bd1098606fd9781f39d0395fee9cbd301f3cc8c93e57fccb790bb39ffeac1d522e6a6a7b30bcce28d910af3aef1ff3a000601cc01d18fd0d501f594d7a109000601cc01b98bc32382fa97128fc8fb0b000d01cc019ad1d556d1e72ac79319c4a50c000701cc01d2f302000b01cc019301001901cc010f80010200000b01034106611701211b0c010c0000001402082a181005020118120501120104010112002a000a0488019f2bdd098607838cc8b0d10398d795a1df01f59ad9c7b90180b8d3bde73ab18384e92383e89cbf0bd6cdb4950afcceafbb31000601a301d49a8fe901f6e4cee509000501a30142f1b98f23a0d4b308001101a3019bd4e956d1e72aeb9f19d9f90c000701a301d5ff02000b01a3019f01001a01a301f3010100000eeb02000ea72be50986078785ccd9c9039abcdd85e701f6a4b7e9f1018180e6b1af3ad1e8dca12397beeac70bdd94f8ed0b82e3ade307b2f88ce103d6a18fa101f7ef9ebd0187a3b8d74397829723b4bb9b5700110198019caca156d1e72b83a719e8b10c0007019801d8870200090198011d0ea703001a019801ea01020000000eb72bf5098601f8b7f4aee10182918c98bf3b93b48b9123beec86d70beaa4829d0b8f8daab309e296b5a103daaf8e9103a0dce78b01cba6bcf571d3bf833f90c58f1cd8fcc1119be4a70982aeb9048cdaf702bae9e1019ddb9156d1e72bb3b71a85a10cb0a106c9cb03dc9701e5c3789d439b20e51c0eb70af709cd0983038101e701a5694d372321150f0b07050301130ed901010000110f010201121e27060101010c0c15031306120000000d0531220d1f110d0403020101020e01c200090d010ecb020104002f0101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1399,1,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block31 (.nil))
      31 2415 0xcdb2a9909861fac9498dca912e7a5dbd0ff08c69ce3ead106a2b79ec5d502ecdef6ce9b01daec93fbdd72d184aec3348dc7e6cd1fa1dea3fb0ab5f4e1a909e5cc98e744000601b401a1eeddcd04000601b4019da9b3bb04000901b401e5bad103000901b401a0e3e7018af6cd7a85df56d1e7269ddb16f89d1300080fee01f101000601b401c720e5210cdb06001901b401118502000508fa010ce52aa309861fc4e8d3dc9712f68bcbeac108ccf9d181ef06a7aec3f8eb02eefdf0aba501dc98a9e6e373ab9bfefd34b6c6f3f31fbaaac5c50abe8e979709eda6b6d907b2f88ce103a4b7bcf302bbd2d9cb019ea59685568af5c32d8be89d16f7b1ef0ca690e505decc8d03a3abd9018be3f37ae5e156d1e726bbe5178aa37f000701bc01bfcf02000501bc013ff920e5210ce507001a01bc01f301010300060eba0110d302000cf92ab709861ff691c9dbf31393d7ac9dc508dab3abb0ab06b19d8edf9702f3bbe3e5b901def0d5bcef74dfcb9ff13588c58ebf1febc388d90acec182f309fcdaf2bd08e1c8feaf03a9c8fbbf02f5edd4e501e0a899a37488a1d73f90c58f21feaacf67000901b801edbcf903000501b8018dbebf56d1e726f7f917aeaf0c000701b801c58b02000601b801dd20e5210cf906001a01b801d20102000010c902000cff2abd09862084f7b9f5b5139cc7d5f9d308deb7ecf1bd06b497f1fdf102f4e7f9d0bf01dfd7fc96d97595d9b6c735a191b0891ffaa4839f0ad3b6d6b50a81aad19b08e5d0e99903ab8e9b8902f79af8b301e190958574be87b164000501db018e8af903000901db01efdcff03000601db01808956d1e72789ff17b9990b000701db01c6dd02000501db0140fb20e5210cff07001a01db01c8010200001107012a060a16070404341301020e0000000d090431230a010101180c03011010011028000a0fe7010d832ac1098613a2bd9cb78708e19098c7c906b694b492ad02f5daddc2c301e09ceba7f575b9e2f0ab35b1c49be520848faaa30ad6dab8e10a84b590af08e8abb0b503ac91dae502f88ebae701e1d5bcf174e1f5ed55000501c80198cb9503000a01c8019d8302000601c801abe556d1e727968317c0b50b000701c801c7e902000601c8018f20e5200d8306001a01c801c10101000009041b180b6d0a08060c0c0828010e1400070ce60110bf02000d852ac3098613a5b7ffd5e108e2bcaeb2cf06b792d59ccb02f6948fbbc501e0bfa2f0c375cbe7cd9d35b9ddd1d3208984fde50ad8aca9f70a85faaff908e9d8d48303acd3bad302f8c89c8101e1f890e774f3ed8b59000501af019deba303000901af01f1fd8503000501af018ec1d356d1e7279c8517c4830c000701af01c8af02000501af01419920e5200d8507001a01af01be0100060490019d2adb098613c8f9a6c69908f2ceb4b79706c2fde297b302fbc4e6e7dd01e3dcbdd7eb77a4a0a7f5369c8ed7fb20c488e7fd0aec82f7ff0a98b9aaf108f9f7ffab03b2e8b8fb02fdfdaab901e597ffef76cb83f354000501af01dceccb03000901af01fafd9d03000601af01c7fb56d1e727e49d17efab0b000701af01cef702000601af019120e5200d9d06001a01af01990100050bba010da12adf098613ceeeed83cd08f5a6e08da306c4faa4abef02fcb7cad9e101e4a1ace98777c8a9e1d936acc1c3d720cdf48f810aefa6daab0a9bc3ea8508fcd2c6c703b3ebf8d702fef0eced01e5dda7db76eef2af55000501b201e7ace703000901b201fcbda103000501b20190f3d756d1e727f0a117f6c70c000801b2018301000601b201a520e5200da106001a01b2019301010000109102000da32ae1098613d1e9d0a2a708f6d2f5f8a906c5f8c5b68d02fcf0fcd2e301e4c3e4b1d577daaebecb36b4daf9c520d2e9e2c30af0f8cbc10a9d8989cf08fdffea9503b4add8c502ffaace8701e5fffbd17780e9cd3f90c58f22ecccf566001201af0189c556d1e727f6a317fa950b000701af01d0c902000501af0142af20e5200da307001a01af019001000605c901ad2aeb098613e0cfc0bbe908fdafe38fc706caefeae9a302ff8ff6afed01e5effa9cdb78b4c68f8536ddda86eb20ebb6848d0af99281af0aa4e3a7c10984e29c9b03b6f6b7eb0381cbb48901e7ad9f9f77dabde33f90c58f2386edbb119be4a760000d01b20191f6eb56d1e72894ad188c9b0c000701b201d3a702000b01b201ad01001901b2011081010100000ff102000db92af7098613f2b093f4850985b8e691eb06d0e5b1a6d70381e8a285f901e7bec7d0af79a0e2bcb1378ef2c9ff2188f7f9990b82fda8b30aae82e4fd098cf1f1ef03ba80f6ff0384a5fba501e8fd96e378c689973f92b5c923a6ae8f119ca5f16b000d01b20192f9ff56d1e728b8b918a1ef0c000701b201d6cb02000b01b201b901001a01b201f0010200000fef02000dbb2af9098613f5aaf792df0986e4fbfcf106d1e3d2b0f50382a1d3fefb01e7e0ff98fd79b2e799a337978bffed218dedccdb0b84cf99c90aafc884c7098e9f95bd03bac2d6ed0384dfdcbf01e99fead978d880b53f9be7eb23abce9d119eede36a000e01b6018fed56d1e728bebb18a5bd0b000701b601bc9b02000b01b601bb01001a01b601ee01020300060391010fe102000dc52b830986148490e7aca1098dc1e9948f06d6daf7e48b0384c0cddc8501e98d9584837a8cfee9dd37c08b8d9321a6b9eea50b8ce8cfb70ab7a2a2b9099581c7c303bd8bb693038780c2c101eacd8ea779b1d4cb3fcae39521c1efe111abd59d65000d01af0193fd9356d1e728dcc518b7c30c000701af01bee502000b01af01c501001a01af01e001020000000dcd2b8b0986148ffbf4a7890992f2c0c0a706dad3fc8d830386a695c08d01ea96f3a6bb7ad591dda537e0f0e4cb21ba90bcad0b93b0948f0abdb7a0e1099ab6d5fb03bf92b5cb0388e7c7a901ebd7ddff79f9b1c33ff0ac9d21d5d6c911b5f4e567000d01e10194d4cb56d1e728f4cd18c5fb0c000701e101c0ed02000b01e101cd01001a01e101d501010000050d1f230d181305150204090a010114000514011502021307180901262a0105021006011011000701ba01010700810000000dd32b9109861498ec9e83970996f78281b906ddcedfabdd0387d2abab9301eafe9a80a57b8b9ff3fb37f9bd869521c8f1b6f30b98a5e7d10ac286ffbf099ebec0e503c0d7d595038a94eaf701ecbfd9e17aaf979d408cc38321e4c3d711bdccbb0982aeb9048cdaf702bae9e10195969556d1e72986d318d0e50cb0a106c9cb03c2b301e5c3789d36d320e5200dd30af709cd0983038101e701a5694d372321150f0b07050301130fcd010101b300350101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1399,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block32 (.nil))
      28 2431 0x131b3409171c0c070a0502010c0000001b01081b083a1b1b030c030101020e1f000501010705ed0100000c8d29cb09861debe7e690cf11f3f1bda3c90891e2909be705fbfb94b6c302dba0dadecd01d0ad9cebfb6d91cc87e531cde8b28b1de1f1eaed09f5fba3cf09a9bfc9a10898bbfbbb038deac38b02ddbed3e901eed9c1ed59000501bc0145f2f7952495a9811388899d09fe91830595aab702dccabb0184a28b7498e924b38d20eff715ebbb28000701bc01a7c702000601bc01c11ce7220c8d06001a01bc01a301010000129b02000c9129cf09861df5d6b0f6fb11f9e783e0fd0894babbf1f305fdf7d6caff02dc93bed0d101d0f28bfd976db5d5c1c931de9b9de71debdd91f109f99f85fb09acca88b5089b96c2d7038eee82e702deb2969d01efa8b4f160000601b9018a84b924a1a395138eafe10a81b7bf0597858302ddbdd70184cde774bf9d24bf9120eff715f2d727000701b901a8d302000601b901d51ce7220c9106001a01b9019a01000511f2010c9729d509861e84bca190bd1282d7adbd8b0898befdb3850680f2b9e9d902ddbfd4bbd701d1d9b2d7816debe3d89f31f6e7bfb11dfabe8cb709fe94d9bd09b199e793089f9eadc10390b3a2b102dfdfb9eb01f09ee1b757000601b901acd8af24b39ab31397e9c70a86b1990599ccf502deeac101858fb174f8eb24d19720eff715fdc127000701b901aaa502000501b9013cf31ce7220c9707001901b901128d01010000000c9f29dd09861e9899b6dd95128ec2bab7f3089defd4df9d0684ebbe92d102dfa59c9fdf01d2e390f9b96eb3f6cbe73297cd96e91e8e94dabf0a84dc9e9509b7aee5bb08a4d3bbf90392baa1e902e1c6bed301f1bcc7bf5e000601bd01daf2f724cb8edb13a4b6cf0a8cfe91059d828d02e0d0f90185e6e975c5d324e99f20eff7168bf927000701bd01acbd02000601bd019b1ce7220c9f06001a01bd01fb010103000604c701000ca329e109861ea28881c3c11294b880f5a708a0c880b5a90686e880a78d02e0988091e301d3a8808ad56ed88085cb32a88082c51e988081c30a888080c109bab9a4cf08a7ae83950393bde1c502e2ba818701f28bbac358000501bc0146f2809b24d788ef13aadd930a90a4cd059edcd902e1c495018692c575ec8724f5a320eff7169395280007038a01adc9020006038a01af1ce7220ca306001a01bc01f30100050ad501e302000cab29e909861eb5e597909912a0a38df08f08a5f8d7e1c1068ae184d08502e1fdc7f5eb01d4b1dead8d6fa092f99332c8e5d9fd1eabd6cfcb0a8ec7c59909c0cea2f708ace391cd0395c4e0fd02e4a185ef01f3a9a0cb5a000601ce01a09ae324eefd9713b7aa9b0a96f1c505a291f102e3aacd0186e9fd6fa881258dab20eff716a1cd0a8fa305e3a903978b01c9d169cf36d31ce7220cab3c001a01ce01e2010200001b07120215141a172a0d0f000807d10111db02000caf29ed09861ebfd3e1f6c512a698d4adc308a8d183b7cd068cddc6e4c102e2f0abe7ef01d4f6cdbea96fc49cb2f732d998c5d91eb5c1f6cf0a91eba7c509c3d8e28b08afbdd8e90396c8a0d902e594c8a301f3f893cf5b000501c00147b7a88724faf7ab13bdd0df0a9a988105a3ecbd02e49de9018795d96fcc8d2599af20eff716a8e928000701c001b0ed02000501c0013deb20e5220caf07001a01c001da010200000107008111bf02000cbd29fb09861ee296e7dcdf12baf48b84b908b2869ca4f70693d1aeac9302e68289b6fd01d6e7d2bacb70c2bdbd953392cabedb1ed7f9bf9d0a9da8bfdf09cebdbf9108b8fad28b039a94bfdb02e8a8f0d901f68ca69d64000601bc018896c525a4e2f113d3d7cd0aa5ded305a9e9c702e7b18b0188aedb70cab725c3bd20eff716c28b27000701bc01b4d702000601bc01b120e5220cbd06001a01bc01be01000501bc01b702000cc129ff09861eec85b2c38b12c0e9d1c1ed08b4dec7fb830695cdf0c0cf02e6f4eda98101d7acc1cbe770e6c6f6f933a2fdaab71ee1e4e6a10aa0cca28b09d1c7fea508bbd599a7039b97ffb702e99cb38d01f6db99a15a000601bc019fa3e925b0dd8513d9fe910aa9858f05abc49302e8a4a70188dab770eec325cfc120eff716c9a727000701bc01b5e302000601bc01c520e5220cc106001a01bc01b601000501bc01ab02000cc72a8509861efaeba2dccd12c9d9fb9dfb08b8e389bc950698c8d3dfa902e8a183948701d893e8a5d1719cd58dcf33bbc9cc811ef0c5e0e70aa5c1f5cd09d697dd8308bfdd8491039cdd9f8102eac9d6db01f7d1c5e75a000601b701c1f7df25c2d4a313e3b7f70aadfee905ae8c8502e9d19101899c8171a4d525e1c720eff716d49127000801b701b501000601b701e320e5220cc706001a01b701aa01000504ca01a702000cc92a8709861effe2c88fe312ccd4debcd508ba8f9fa79b0699c6f4e9c702e8dab58d8901d8b69fee9f71aed9eac133c3e381ef1ef5bbb4a90aa793e6e309d7dcfccd46000601dc019d9efeef01f7f8ffa90187a3b8d748cdbeb125c8d1ad13e6cb990aafd28705aef9ab02ea8adf0189b1ef71b6db25e7c920eff716d7df36000701dc01b7fb02000501dc013eed20e5210cc907001a01dc01a601020000140e011306180f0914042b070f040202100000000101241e0970050f27160a24000a04a9010ccd2a8b09861f89d192f68f12d2caa4fa8908bce7cafda7069bc3b6fe8302e9cd98ff8d01d8fb8effbb71d2e3a4a533d495edcb1effa6dbad0aaab7c98f09dae7bbe143000601b7019ea2becb04000601b701b1c5d1d704000901b701ccada703000901b7019d98e10189ddcb78ffa956d1e725f3cd16defb13000701b701b98702000601b7018120e5210ccd06001a01b7019f01010000119502000cd32a9109861f98b7838fd112dbbaced69708c0ec8cbeb9069ebe9a9cdd02eaf9aeea9301d9e2b5d9a57288f1bafb33ece28f951f8e87d5f30aafad9cd109dfb79abf4c000601b7019fe7de9504000701b7019a968903000901b701d78eb903000901b7019eddbf018a9f9579b8f756d1e72685d316e9e513000701b701bad902000601b7019f20e5210cd306001a01b7019401020000119102000cd52a9309861f9daea8c2e712deb5b1f4f108c298a2a9bf069fbcbba6fb02ebb2e0e39501da84eda1f3729af697ed33f4fbc5831f92fda9b50ab0ff8de709e0fcba8907b2f88ce103a0a9be8302bbd2d9cb01b2b6acef568af5c32d8be89d16dad9bf0ca690e505decc8d039f9f89018ab58379cc9156d1e7268bd516edb30cb0a106c9cb03bb9f01e5c3789d3fa920e5210cd50af709cd0983038101e701a5694d372321150f0b07050301131190010201ba00370101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1399,1,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block33 (.nil))
      27 2527 0x14ad02000bab28e909861bfa92bdc59910e2f1bec38f0bfdbee3c29d07cfede29ec105cbd0bfc18502c5a4cbb4eb01c395fa868d669de4c0932ebc8ae2fd1bf0eceecb09a5cefa9908ddfebdf707d691aacd02f4d4e9fd02c7b0b8ef01dfccbfcb61000601c101bcf1e321f0b89711edd99b09ada2c504ebbef102c6c3cd7bf2fd6cebef228cab20eff714bacd09a6a305e3a9038ce12f000601c101d71ce7230bab06001a01c101ac0102000014a702000bad28eb09861bff89e2f8af10e5eca1e1e90bffcdaab3cb07d199f889c705cccee0cba302c5ddfdaded01c3b8b1cedb66afe99d852ec4a498eb1bf5e2c28d09a7a0ebaf08dfc3ddc107d7bece9b02f596c9eb02c7ea9a8901dff3f98d66000601ea01c8b8b521f6b5a111f0ecbd09aef5e304ecac9702c6fd9b7c88eb6cff892292ad20eff714be9b09a7f505e3a9038da72f000601ea01e11ce7230bad06001a01ea01a6010200003e06020119300a0c02081012060d0b01100000000b011b0116020a682d031e0612010e28000b0fbf01b328f109861c8defd391f110eedccbbdf70c85f8ff87d507d59eb9cad905cfc9c3e9fd02c78a9398f301c49fd8a8c566e5f7b3db2edcf0bab51c84c3bcd309ac96bef108e493bc9f07dbc6b98502f6dbe9b502c997bdd701e0eaa5d35c000501d50141eb8cab2288acbf11faa6a309b3efbd04eef48902c8aa857ccab568f8cb22a4b320eff714c98509aceb05e3a9038ef930000501d50138ff1ce7230bb307001901d501149301010000040e07230907542214061b161200080deb0113ef02000bbf28fd09861cabbbb3c4f51180bd9ef6930c92d0a8afe907dda7bcccfd05d5bf8aa7b102c9e2beeeff01c5eea5dc9967d293e1872f8e88fdc91ca285b1df09b681e5f508edb2f9db07e3d68ed902f9e6a8c902cbf284f301e2d6fedf61000601be01b0b49722ac9afb128d99ef09bde2f104f483ed02cb83d97dcdc968f8cb22c8bf20eff714ded909b6d705e3a903929d2f000601be01bb1ce7230bbf06001a01be01ee01000605fe01c9298709861cc48feec4e3118fa38f8fd50c9d998ae6cf07e484a9e49b05dab6afdac702cc81b8cc8901c79abbc79f68acabb1c12fb7888aef1cbad1d3a909be9b9be308f58d97cd07eab8c0df02fcaf87ef02ce92eaf501e49c9ea95c000601be01ea95b122ca8cad129cfa9909c6838704f8a6ab02cda3df7ebaef68f8cb22e6c920eff714f0df09bef105e3a90394fb2f000601be01ed1ce7230bc906001a01be01d101000605fe01cb298909861cc98793f7f911929df2aeaf0c9fa7d1d7fd07e5b0bfcfa105dbb4d0e4e502ccbaeac58b01c7bcf38fed68beb08eb32fbfa1c0dd1cbfc7a6eb09bfed8cf908f6d2b79707ebe5e4ad02fcf0e7dd02cecccc8f01e4c3d7eb5c000501c10142f5dc8322d089b712a08dbb09c7d6a504f993d102cdddad7ed0dd68f8cb22eccb20eff714f4ad09c0c305e3a90395c130000501c10139f71ce7230bcb07001a01c101cb0101000013c102000bcf298d09861cd2f5dedea5119893b8ebe30ca3c4dfbad907e888eba5ad05ddb192f9a102cdadceb78f01c881e2a18968e2b9c8972fcfd4acb91cc9b2cdef09c390efa508f9dcf6ab07eec0abc902fdf4a7b902cfc08ec301e592caef66000601c1018ce9a722dc83cb12a6b3ff09cafce104faee9d02ced0c97efcb968f8cb22f8cf20eff714fbc909c3e705e3a90396cd2f000601c1018b1ce7230bcf06001a01c101c00102000013bb02000bd1298f09861cd7ed8491bb119b8e9c8abd0ca5d3a6ac8707e9b58190b305deafb483bf02cde780b09101c8a499e9d768f4bea5892fd7ede2a71ccea8a1b109c4e2e0bb08fba295f507efedcf9702feb687a702cff9efdd01e5ba84b166000601be0198aff922e280d512a9c7a109cccfff04fbdbc302cf8a977f92a768fbf322fed120eff714ff9709c5b905e3a90397932f000601be01951ce7230bd106001a01be01ba01020000000bd5299309861ce1dbcef7e711a183e2c7f10ca9f0b48ee307ec8dace6bf05e0abf697fb02ced9e4a29501c8e988faf36998c7deed2fe8a0ce831cd893c8b509c886c2e708feacd58907f2c896b302ffb9c78302d0edb29101e688f7b563000601be01afbd9d22edfae912afede509cff6bb04fdb68f02cffdb37fbe83699fff238ad520eff71586b309c8dd05e3a903989f2f000601be01a91ce7230bd506001a01be01af01000601be01db299909861cf0c1bf91a911a9f48ca3ff0cb09c88e2ed07f091eea7d105e3a6d9b6d502d085fa8d9b01c9d0afd4dd69ced5f5c33080ecefcd1ce6f4c2fb09ccfc96a90982fcb3e707f6d0819d0380fee6cd02d29ad5df01e6ffa3fb5c000501b80143d2919322fff28712b9a7cb09d4f09504fffe8102d1aa9d7fffcd69d691239cdb20eff715919d09cdd305e3a90399f130000501b9013ac71ce7230bdb07001901b901139f02000601b901e729a509861d8e8d9fc4ad11bbd4dfdc9b07f89af1a9f505e99c9ff48902d2dea5e3a701cb9efd88b16abaf2a2ef30b285b2e11d84b6b88709d6e7bdad098c9bf1a307fedfd6f1038489a5e102d4f59cfb01e8ebfd8756000601b90197b8ff23a3e0c312cc9b9709dee3c905858de502d483f1018182e16ac2b523c0e720eff715a6f109d7bf05e3a9039d9501c9d169cf3b831ce7220be73c001a01b901ff01000503b2010bf329b109861dabd8fff7b111cdb5b394b70880a3f4ac9905ef91e6b1bd02d5b6d1b9b301ccedcabc856ba78ed09b30e39df5f51da1f8ad9309e0d2e4b10995bbaedf0886efacc5038793e4f502d7cfe49701ead8d69357000501f90144dce0eb23c7ceff12df8ee309e8d6fd058a9dc902d6ddc5018285f5729f9723e4f320eff715bcc528000701f901a0b902000601f901bf1ce7220bf306001a01f901e1010100000c180513080a17020203100815020e0c1000000006101a0317100c1301013a0806010e28000714010422020a247a1818041101030c0d000a02f9010bfb29b909861dbfb695c48911d9a0c08f9f0885d4cbd8b105f38aeadab502d79c999dbb01cdf7a8debd6befa1c3e3318483cdad1db5cefb9b09e79aa989099bd0ad87088ca4bafd03899ae4ad02d9b6e8ff01ebf6bc9b57000601b9018afbb323dfc3a712ebdbeb09efa3f5058dd2e102d8c3fd0182ddad72ebff23fcfb20eff715cafd27000701b901a2d102000501b9013be71ce7220bfb07001a01b901cd01000501b9010c8729c509861ddd81f5f78d11eb8193c7bb088dddcedad505f980b197e902d9f4c4f3c701cfc5f692916cdbbdf18f31b59c90c11dd390f0a709f185d08d09a4efeac30894b490d1038ca5a3c102dc91b09b01ede395a70187a3b8d745d0a39f2483b1e312fecfb709f997a90592e2c502db9dd10183e0c173df9b24a18720eff715e0d10cb0a106c9cb03a5f501e5c3789d3ca31ce7220c870af709cd0983038101e701a5694d372321150f0b070503011312b1010101b600310101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1399,2,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 231 0x10850200050601f30100050601f10100051f01e302710d1131090804021924030207010e050fe11400055901d70100052601cf020204190f0801061211050101181304010c01060201010101181b00055301c90100050601c10100050601ab0100050601a301000521019f02170113011c1814010101080d1c15030110050f9d020300000f9b020100000f8d020f07010f0a18180a0b031404180d0802010112050200000f833c00051e01f502041818070c040116170303040901040410050200000eed1900050601db020100000ecd02230c018417050f24090c010a05021600450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1399,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block35 (.nil))
      36 225 0x11f50200050601e50100053601dd0215075702060111070c0c0f0303040e0511db1400051701c1020a09360803170e01171918010c0511110005018e0111b90200050601ad0100050601a90100051a01a1021c0c05072d140402310d0a020c0502000011971500050601056e0111890200050601f70100051f01d5020b270206120a0e1502013e0801020e0510d31400053701cb0100053701c50216070421111918083504030201020e0502000010c102010704030602040c4818180b0a020101100510bf02030000109b32000506019502010000109302010900450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1399,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block36 (.nil))
      36 251 0x14bd02120b060106121701180b0a180317010d050301010101160502000014b12000050601a902010000149702030302010a0f150312364701170121040b01120502000013f302762c051909082b0c0504080106010e0513ef0203000013d53a00050601cf0100050601c30100050601bf0100050601b30100050601a30201000013830700050601e50100052f01d1021d070c0c1701210f30040d080c0512cf0205011930090e16031602090404030104102400052d01b50100052d01a702101a08190e011701290715040c0512a5021a0802182b09142d0208060406020e05040000129d02010000128f0201000011ff02013600450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1399,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 260 0x10850200050601f30100050601f10100052101e302140315130216080111041b0b0d030a0c10050fe11600056201d90100053101d102110205280f110d0a2e030f0108010e050fcf0214041103240c5e120814041b01050b05102600056001c90100050601c10100050601ab0100050601a30100051f019f020101010403030117013c1c500b6e0e050f9d020300000f9d020100000f8f02080c2b05111b0201012c0413032e000551010f8d022515060317021a07010b03010c050400000f831600051c01f5020513190c081507150225150806020e050200000eed1700050601db020100000ecd020b0c190b0138042c0d020604010101011005021b00450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1399,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block38 (.nil))
      36 269 0x11f7020d0605080e1a17010a0d0118180f0208100511f51700051f01e50100053901dd0201180b0d062604141903031203010e0511db1400051a01c1020803040301bf450f0a0201020610010e0511140005018f0111b90200050601ad0100050601ab0100052001a30202020101050101070b06305c300421070108120502000011971b00050601057c0111890200050601f70100051d01d50202230d11086f021324020f080c0510d31200053401cb0100053401c5020c0c1820071113022705090707070101100502000010c102080b01132301861a021d140a0510bf2900051f019d02010000109702041b305e1601030c0a13130401080e05109502030000109302012200450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1399,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block39 (.nil))
      36 308 0x14bf02090202021b450315034814042c1c1207100514bd021302051a182005030719071102070d010101120504000014b13100050601ab020100001497020d01180c1c08111e010d0b0207040507100502000013f3027106011f0e020107111107180e090a0d0201120513ef0203000013d53c00050601d10100050601c50100050601bf0100050601b30100050601a30201000013830700050601e50100053d01d102020101010101180e0a1204026007110d210202140201160512cf020b05010a0e1701101e01010e2002020704040701143200053101b50201000012a70232170f17060301082107031402010e0512a50218210e02101a072f01020701070303021005040000129f0202030201180b030a0701b1081005040e05129d0203000012910201000011ff02015400450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block34 (.cons rankEight1155Head1229component_07Block37 (.nil)))
      19 1477 0x15c3020104180d2325271204010a0515c102030000158f02010000158102070329050101180b0c0a02270a0d0e0514ff0203000014fb3600050601ed0201000014d902223101180611010b0d17071002010e0514d702031c001a0bee010501281e7a0215100f1105010c0d000709fe0115c102000b8128bf09861b92c9ac92cb10a4df9abead0bd18d92f5d707b3ce97d6c305b6f588ea8f03f0af86a79d02bbefb2c7c102a9e983e4ab01bdc2eb91a763a381a1b92d8ff4f7f71b89c694e1098397b1cb08bdd0a6e507b9dabee702e9f08cf702bdf3bfcd01d99087e162d8e0cf3fcaa6a920f2f5c511abc4d1098acecf04d9c7d302bd89e778a7f769d8cd218e8120eff713eee70983e905e3a90381a301a1000601c601851ce7250b8106001a01c601c001020000158d02000b8f28cd09861bb58cb1f8e510b9bad195a30bdff3838f9907bd83b0c3ed05bde8f0b1e103f5a6abdab302bf819096cf01bfb3f08dc964a1a2abd72dc9a6f0f91babfdddaf098ed4c9e508c8b583eb07c397b88902edbcabf902c187e88301dba49aaf63d6a3a1409b94e7219ce18b11c1cbbf099695a104dfc4dd02c09d8979c0f96adf8321b88f20eff7148889098fa705e3a903858d01a0000601e501cb1ce7240b8f06001901e501158c01020000070201130203260802541a070116031b12020201141b000906d2010506c7010b9328d109861bbefafcdf9110bfb097d2d70be49090f1f507bfdbdc99f905bfe5b2c69d03f6dadafba702bff3f488d301bff8df9ee564c5abe5bb2dd9d9dcd51bb5e984b30991f8ac9108cbbfc2ff07c5f1ffa502eebfebd502c1fbaab701dbf38db363fa91dd40b2a28b21a8db9f11c7f2830999bbdd04e19fa902c190a579ecd56b85b721c49320eff7148fa50992cb0191000501c6019901000601c601df1ce7240b9306001a01c601fd0101000014f702000b9528d309861bc3f2a292a710c2aafaf1b10be69ed7e3a307c187f284ff05c0e3d3d0bb03f7b4f2cbe102c0ada681d501c09b96e7b364d7b0c2ad2de1f392c31bbaded7f50993ca9da708cd84e2c907c79fa2f302ef81cbc302c2b58bd101dc9ac6f5648c88fb40bde8dd21aed8a911cb85a5099b8efb04e28ccf02c1c9f37a82c36b98d121ca9520eff71492f309949d05e3a90386df01a0000601c601e91ce7240b9506001a01c601f60102000014e902000b9928d709861bcde0ecf8d310c8a0c1aee50beabbe5c5ff07c3e09ddb8b05c2e095e4f703f8e9a1ecd502c1a089f3d901c0e085f8cf64fbb9fc912df2a5fe9f1bc4c9fef90996edffd308d08fa1dd07c9f9ea8f02f0858b9f02c3a8ce8501dce9b9f964aff7b740d4f68121bad2bd11d1abe9099eb5b704e3e79b02c2bd8f7aae9f6bbf8521d69920eff7149a8f0997c105e3a90387eb01a0000501cb0137fd1ce7240b9907001a01cb01e8010203000601fb0114d502000b9f28dd09861bdcc6dd929510d190eb8af30bf0e7ba9a8907c7e4df9c9d05c5daf983d103faf7e8de8302c2cc9fdedf01c1c7acd2b965b1c892e72e8af29fe91bd3aaf9bf099be3d39508d4df80bb07ce81d4f902f1caaae902c4d5f1d301dddfe6bf67000501f40140f7c9f721ccc9db11dae5cf09a3af9104e6af8d02c3e9f97aefe96bf8d321e89f20eff714a4f9099cb705e3a90389bd30000601f4019b1ce7240b9f06001a01f401d4010200000a0101031301042607035420032f020c010c12000000091005180a1e081502010c08030118140401122e000701c901010700810000000ba728e509861bf0a3f2deed10dcfbf885db0bf9a1d5dfc107cd95b6c8b505c9d3fdacc902c4b1e7c2e701c2d18af4f165f9db86af2eabd7f7a11be781c7c709a2ab97ed08daf3fee307d3b6e3b102f3d1aaa102c6bcf6bb01defdccc70187a3b8d741a5e4bf21e4be8311e7b2d709a9fc8904e9e4a502c5d0b17bc7a16cc5bb2280a720eff714b3b109a2ff05e3a9038bd501c9d169cf38c31ce7230ba70af709cd0983038101e701a5694d372321150f0b070503011314b9010101c2001f0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block42 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1229component_07Block30 hcut04) (.cons rankEight1155Head1229component_07Block23 (.cons rankEight1155Head1229component_07Block26 (.cons rankEight1155Head1229component_07Block29 (.nil)))))
      15 410 0x14ed02110105010a0e1828021e081002070b020102121600056d01df01000b6d01cb02020306123a0c010118480c0408481801100514c90203000014b7020a05090e0a18180d0a0107090818020705070301143200175601eb020c050403180b160d13121e060e050601100502000014dd1900050601d70100050601c90201000014b5020704110a18090f541d06160316020b01010c1205021d000601010e0281011401250f0b0d0c24080d0d0201010a01100000001b040104180a0a030b0e0c0b01181812030101021429000a01ca010b8f28d709861bce9780898310c8c18085b50bead38083ef07c3ef8082bb05c2eb8081e703f8f18081a502c1a58080e901c0e38080bf64fd8080a12df380808f1bc5808089099780808308d0a097ad07c397b88902f08add8f02c187e88301dceceb8964b1bca7409b94e721bb948d11c1cbbf099695a104e3f0cb02c09d897ab08f6adf8321b88f218e81148889098fa705e3a903858d01c9d169cf37cb1ce7240b8f0b8109cd0983038101e701a5694d372321150f0b070503011314e7010101c0000d0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1381,1,true⟩],1755,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 1785 0xddf2b8b098614898ed88499098fe3e2999706d8afc881b30385a1a0dddd01e9c793d1eb7aabaeedf537cdf2b1fb21aede9dfd0b8fca89ff0ab9eeb8f13e000601ab01bdfa92fb01ee8fd1a579cfedf33fdacbed22829df311affdb519000d01ac0194a1fb56d1e729aadf18e6b90c000701ac01c5bf02000901ac011f0ddf03001a01ac01e3010009098e01cd02000df12b9d0986099bddaee7b906e191a2a9dd03899f8fcd9301ebf989aea57bcbce85fb3896ddd49521dab898f30b9e92ddd10ac7c6e9bf3a000601a801c2c2a39501f0c7c4cb09000601a801ae858322aee59d11c6debb0b000d01a80195e49556d1e729e0f11986f70c000701a801ca9102000b01a801f101001a01a801cc01000501a801c502000df72ba30986099fdb9dd6ef06e48795e1eb038ac989f2a501ecdf85f7e37c81838dfd38af81b4f321e980ecc50ba380a4970acc8ef9d93a000601a801c484fdf301f1afc0ad09000601a801c9edb522bdd2ab11cea9bd0b000e01a801a4f356d1e729f2f71991e10b000701a801cbd702000b01a801f701001a01a801c4010200000fc102000dfb2ba7098609a2af92a19306e680b8879f038bbab0e0b101eda383d3b77ca4d193a938bf99a08721f2dbf9d10ba69ed39b0acf94af9540000701a50186e58701f1f4e89908000601a501dcb38122c7c5df11d3b0e90b000e01a501d08756d1e729fefb1998fd0b000701a501ccdb02000b01a501fb01001a01a501c001000506bc010dfd2ba9098609a3d98cc6a506e6fd8999f9038bf38497b701edc582c1a17cb6b895ff38c7a595d121f7c9c0970ba7edeadd0ad0d789f337000601a501c5c7d8d101f297bc8f09000501a50140e5d5e722ccbfb911d5f4bf0c000d01a50196e5d156d1e72a84fd199ccb0c000701a501cd9d02000a01a5010dfd02001a01a501bd01000601a501892bb5098609abd4eaa59106ece8f08a95038ec6f8e1db01ef90fbd49d7da1a2a68338f7ecd78d2294dae7bb0bb1c8f7e90ad9e7aaa736000601a501c8cd8e8d01f3e7b3d309000601a5019da6cb22ea99d511e58ac30b000d01a50197e78d56d1e72aa98919b29f0c000601a50103d0a903000b01a5018901001a01a501af01000601a501932bbf098609b2a6cddeeb06f1d885e7d70390e299f4f901f0baf5f9af7dfaa5b3b139a0a8a2ff22acfec8990bb9d4edb30ae1b4effd07a6e0cca303cb91cfff01f594d7a10185c4d48541cbd4c92382fa9711f1dcf156000d01a30198d2ff56d1e72ac79309001701a3019301001a01a301a301000607eb019f2bcb098606f7c3ecd7f30393b68ebf9d01f286ef8cab7ee58fc3b539d0efe4bb22ca8fefbd0bc3affabf0aeac590b109d1f789f903ce9785bb039ba7d8d301c689f0877096bb8b48001901aa0199d4bb56d1e72aeb9f09001701aa019f01001a01aa019501000802c8010f8d02000ea72bd3098606fbb6b1a2db039598dc9bb501f38eeac3d37facabce8d39f19fbae322ddc689d50bc9ecd8c70af0cffba909d7ac98b103d09ad3e3039d8eddbb01c6f991cf70d5bcb34d0019019e019aaae356d1e72b83a7090015019e011e0ea7030019019e010f8c01020000000eb72be309860398ddf7d3e501f59ee1b2a30180bae3e3bd3ab1fee7b32384b2be850bd6e694d70afce5d19909e296b5a103d4a1f0b303a0dce78b01c8d7d4df71d3bf834b001901a5019bd7b356d1e72bb3b709001101a50135f920af1d0eb707001a01a501fb01010000010700810eed02000ec52bf10986039beabfd58f01f78cd9b3890181b7b4f6973aead29eb923a6b1abef0be290b9a50b87b8ccab09ebd3aec303d7e899b903a3f18fc101ca9aafbd72c1e1a9510019019b019ceeb956d1e72bddc5090015019b011d0ec503001a019b01ec010200000ee702000ecb2bf7098601f7f2d5fcc70181ece9fe993b82f5ff9723b4f9ffc10be6fdffeb0b8c80dcc509efdb99ad03d9aaf49703a59eb38f01caede8d372f182a747001a01c001af9756d1e72befcb08001501c0011c0ecb03001a01c001e6010200001b032a06210a020101060d03031b14140005140122021d01181e0701021f1708050204021011000a02c7010ecf2bfb0986018290b883c53b938deaab23bed58ccd0bea9caeef0b8f86928109f2b5e0c903daacdbab03a691f5c301cba5b9b77390c2fb38001a019201daab56d1e72bfbcf080017019201cf01001a019201e101010000000ed12bfd09860182a29f869b3b9b99dff523c3c2d3930bebebc6b10b90c8ecdf09f3e3849703daedcef503a6cbd6dd01cbc1a1e973a0a3a53ea8c9ad1ca9dbc310ffb6f508f3c1ab0485fae502b6e3a3019deff556d1e72c81d113bca30cb0a106bee102f9cf01e2c976d7439b20af1b0ed10ae509cd0983038101e701a5694d372321150f0b07050301130edf010100000edb021302030c14100d0201070910030203010501010114050201b100390101000100
      (by decide) ⟨877, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1381,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block43 (.nil))
      28 2093 0x10f302000cff2aab09861fd095d4fe9f12fcf3b2fef908d085f4a2b706a9d190ffd302f081fc8bbd01dce7caba8b73d4ddedd534c9b6a69b1fc5d3e3dd0ac1f1a19f09f0ecb5d108e5d0e99903a5cee79b02f79af8b301e190958572fe9c935f000501b8018e8af903000901b801efdcff03000601b801969b56d1e72789ff17b9990b000701b801c6dd02000501b80140fb20af210cff07001a01b801f2010005038801ed02000d832aaf09861fd9f480b9a31382df99ef9508d2d9e8ecdb06abcab3a58702f0f3a2f9c901ddabc895df73f8abf38134d9ce91af1fcfaef0e90ac58fd0a309f3f1eb8d08e8abb0b503a6d0ceaf02f88ebae701e1d5bcf173a1cfc75e000501d00198cb9503000a01d0019d8302000601d001c1af56d1e727968317c0b50b000701d001c7e902000601d0018f20af210d8306001a01d001ec01020000050202031809190e10320501130401011016000706840110e902000d852ab109861fdee39696e51385d58da7a308d483e391ed06acc784b7e102f1abf6b0cf01ddcdc783c9748a92f5d734e1da86f91fd49cb7af0ac6dee7e509f5b4c5eb08e9d8d48303a791c1f902f8c89c8101e1f890e773b3a9a15f000501b2019deba303000901b201f1fd8503000501b2018cd6f956d1e7279c8517c4830c000701b201c8af02000501b201419920af210d8507001a01b201e801000501b201c302000d9d2ac9098613a8dbf6c8cb08e3fb9ecfc506b89ed2989902f6d3dfc59701e0e5b9a9c175dfe795df35c2e989f1208ebf85f70ada9581fd0a87d586d308f9f7ffab03ad9cacf102fdfdaab901e597ffef7587ddd958000501b201dceccb03001101b2018ed9f156d1e727e49d17efab0c000701b201cef702000b01b2019d01001a01b201c201000501b201bd02000da12acd098613aec7ddb8e708e6cf9399e906ba97f4bdcd02f7c586b3a301e1a9b785957683b59b8b35d380f58520989a93830addb3b1810a8adabc8f08fcd2c6c703ae9e948502fef0eced01e5dda7db75ab918d58000501b201e7ace703001201b201858556d1e727f0a117f6c70b000801b2018301000b01b201a101001a01b201bc0102000010b902000da32acf098613b1bdd0f0f508e7f98dbefb06bb94c5d0a702f7fdd9eaa901e1cbb5f2ff76959c9de135db8ceacf209d87d9c90adf82c8c30a8c9d96ed08fdffea9503aedf87cf02ffaace8701e5fffbd175bceae73ea8c9ad22ecccf566001101e7018f9acf56d1e727f6a317fa950c000701e701d0c902000b01e701a301001a01e701b8010200001e2a090f1e090403010108101602030f0302010114000000030204020302020118301008095001061833090c0c0d1634000b038901ad2ad9098613c08b9289bb08eecaf0f8d506c083dbade902fa98fafdc701e2f5b0989176ee9fab8f3683c8b6c120b5abbaa70ae78ebe8d0a93eadcc30984e29c9b03b1a3c9c10381cbb48901e7ad9f9f7695aba93ea8c9ad2186bba910ffb6f560000d01b2019086c156d1e72894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201a901010000109902000db92ae5098613d1cec6da8f08f6c6ced7c106c5efc29e8502fcecefc7eb01e4c1a9ab8d77d989bb9336b48ff7fd20d2bce1cb0af0e9cb990a9cfafcf7098cf1f1ef03b4a8fefd0384a5fba501e8fd96e376ffc5c53eaab6db21a495c510fff7d36a000e01d70187fd56d1e728b8b918a1ef0b000701d701bbd902000b01d701b901001a01d70198010200001a04010104230d0a0935130401190e0000000b1a081c14061602290714050c24000b05e801bb2ae7098613d4c4ba929d08f7f0c8fcd306c6ec93b0df02fda5c2fef101e4e3a898f777eaf0bde936bc9bedc720d7aaa8910af2b8e2db0a9ebdd7d5098e9f95bd03b4e9f2c70384dfdcbf01e99fead977919f9f3eb3d9c121a98f9f1182bba960000d01af01919dc756d1e728bebb18a5bd0c000701af01bc9b02000b01af01bb01001a01af019501000601af01c52af1098613e391fbaae308fec2acb6ad06cbdba98ea102ffc0e4928f01e68da2be8978c3f3cb9736e4d7b9b920efce88ef0afac4d8a50aa68b9dab099581c7c303b7aeb4b9038780c2c101eacd8ea777e9dfe13ee287bf21c1efe1118f8dd760000e01af0189b956d1e728dcc518b7c30b000701af01bee502000b01af01c501001901af01108702000601af01cd2af9098613eee9c98b9b0983ea95caf506cfcdedd9890381a3b1eea701e7959df5b1798b8fd5ef3785878fe1218384a3870b8181b6ad0aac9688a3099ab6d5fb03b9b282e10388e7c7a901ebd7ddff78b0c6c93f8792d721d5d6c911999caf60000d01af0192dfe156d1e728f4cd18c5fb0c000701af01c0ed02000b01af01cd01001a01af01fb0100050385010dd32aff098613f7cba3b3c50987e884baab06d2c3e191970382cdac93b901e7fb9abeef79c0c4ddf1379daaf0bf2191ccf6d90b85eefcf30ab0de98bd099ebec0e503baf4ddbf038a94eaf701ecbfd9e178e5d3d73fa2fb8921e4c3d711a0e7b161000e01d601a0bf56d1e72986d318d0e50b000701d601c2b302000901d601200dd303001a01d601f30101000003010901081d191303010130020a0904100000000b0e17021c031d0e32090c0102010e28000a01b1010dd92b8509861480acfddbef098be5f3a9e106d5b9d4c9a50383f7a6b8cb01e8e19788ad79f5f9e5f337b5ced19d21a095caab0b8adcc3b90ab5a6a8d707a6e0cca303bcb7b89d01eda7d5c3799ae0e53fbee3bb21f3b0e511a8b2b308f3c1ab0485fae502b6e3a30193e19d56d1e72998d918dbcf0cb0a106bee103c3f901e2c976d735f920af1f0dd90ae509cd0983038101e701a5694d372321150f0b07050301130feb010101a7002f0101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1381,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block44 (.nil))
      29 2550 0x12c102000c9729c309861dd380eaffb711e580c099a1088b809d978f05f78095b38b02d98089dd8501cf8085eb836cb6f0e2dd31a4cac4931dc9938fa509eddbdab709a1dfc7b9089f9eadc1038b9fed9302dfdfb9eb01ed938ea55b000601d301acd8af23f7a1991397e9c70a86b199059184df02deeac10183b4936df3c524d19720b9e515fdc127000701d301aaa502000501d3013cf320af220c9707001a01d301c00100050efa010119130401121905181502050f02041010000b01e1019f29cb09861de6bdc1f5bf11f0d88df9d90890a886abd705faf2d9fdf302dae2d7b99d01d08881a2ab6cfe8cedb531c4fa9abb1ddcc9a9bd09f498b8bf09a7eab2b108a4d3bbf9038da3bbbb02e1c6bed301eeaef0bd56000601e101daf2f7248eee9113a4b6cf0a8cfe910594b4a702e0d0f901848abb6ebbdd24e99f20b9e5168bf927000701e101acbd02000601e1019b20af220c9f06001a01e101ad0101000024190a1d0404190f0b1006010c00000012062427121905181202010201010e24000a12fa010ca329cf09861df09bedb0c311f6c3f4e9f50892fbfaf5fb05fcebfca3a702dbd3fea7a901d0cbfefdff6da1daf2e131d59285cf1de6a4b6c909f7b6e7c309aaefe7ed08a7ae8395038ea5a2cf02e2ba818701eefce1c957000501b90146f2809b249ad4cd13aadd930a90a4cd05968c8b02e1c4950184b5cf6edfe924f5a320b9e516939528000701b901adc902000601b901af20af220ca306001a01b901a501000604b201ab29d709861e83d8c4a6cb12829bc2caad0898a3e48ac30680dec0ee8f02ddb6cc83c101d1d3fab5a76de8f6fdb931f5c1dbf71df9dad0e109fdf3c5cb09b0fad2e508ace391cd0390a8f0f702e4a185ef01f098c3e156000601bc01a09ae324b2a1c513b7aa9b0a96f1c50599bbd302e3aacd01858bf76fa881258dab20b9e516a1cd27000701bc01afe102000601bc01d720af220cab06001a01bc019301010000128b02000caf29db09861e8db6efe1cf128887a9bac9089af7d8d4e70682d7e393c302dea7f2f1cd01d297f890fb6e8cc582e53285d9c78b1e83b5dded0a8191f4cf09b48088a108afbdd8e90391aad88b02e594c8a301f0e6b4ed60000501bd0147b7a88724be888113bdd0df0a9a9881059b93b702e49de90185b78b6fcc8d2599af20b9e516a8e928000701bd01b0ed02000501bd013deb20af220caf07001901bd01128a010204000802f601bd29e909861eafc187f09d129cc0d1c3ab08a49db0d8e50689c09b96b902e1b4baf2f701d485f091e16f899695bf32beacfe911ea5b4cbd70a8cbc999d09bed383b308b8fad28b0394f1819102e8a8f0d901f2f780d756000601b9018896c524e7aed313d3d7cd0aa5ded305a186d502e7b18b0186ce9170cab725c3bd20b9e516c28b27000701b901b4d702000601b901b120af220cbd06001a01b901ed01000602f101c129ed09861eb99fb3aba112a2acb8b3c708a6f1a5a389068bb9bdbbed02e2a5e1e18301d4c9ededb56face49aeb32cec4e9a51eaf8fd8e30a8fdac8a109c1d8b8ef08bbd599a70395f2e8a502e99cb38d01f3c4f1e356000601b8019fa3e924f3958f13d9fe910aa9858f0f000501b801e8a4a70186f9a570eec325cfc120b9e516c9a713000701b801b5e302000601b801c520af220cc106001a01b801e501000804a001000cc729f309861ec7ecf4c3e712ab8e92dbf108aaef9492bf068eafb0f3fb02e3cfdc869501d5afeab6f36fe299a2ed32e6e8ca831ebdd8acb50a94c88ee709c6a0c98944000701b401b5c38301f4b9dbb508000601b401c1f7df2584eee913e3b7f70aadfee90f000501b401e9d1910187ba8371a4d525e1c720b9e516d49113000801b401b501000601b401e320af210cc706001a01b401d901000601b401c929f509861eccdc8aa1a912ae848693ff08ac998eb7d1068fac8286d502e488afbd9b01d5d1e9a4dd6ff480a5c332eef4bfcd1ec2c5f2fb0a9697a6a909c7e3a3e742000601b40197f6b6cd01f4e0d3fb0185c4d48548cdbeb1258ae28713e6cb990aafd28705d592a702ea8adf0187cfcd71b6db25e7c920b9e516d7df36000701b401b7fb02000501b4013eed20af210cc907001a01b401d501000508e3010ccd29f909861ed6bab5dcad12b3efed849b08aeed8381f50691a5a4ac8902e4f9d6aba701d695e780b17097ceaaef32ff8caae11ecca180870a99b5d5ad09cae8d9a343000601bb0198f89de104000701bb01a19f8503000901bb01a791f503000901bb0197f0a30187fae178ffa956d1e725f3cd16defb13000701bb01b98702000601bb018120af210ccd06001a01bb01cd010100000107008111c302000cd329ff09861ee587f6f4f312bcd1c7acc508b2eaf1f1ab06949b97e49702e6a3d0d0b901d6fbe3c9ef70cd83b2f13397b08bbf1edae9d3d90a9ea39bf309cfb0e9bd50000701cf01baf8bf03000601cf01aff4d89b04000901cf01b1e1ab03000a01cf01b2bd0188bbbf79b8f756d1e72685d316e9e512000701cf01bad902000601cf019f20af210cd306001a01cf01c20102000018191709140c0302010101240b0112071016000705e10111bf02000cd52a8109861ee9f78cd2b512bfc7bae4d308b494ec96bd069597e8f6f102e6dca487bf01d79de2b7d970deeab5c7339fbc81891edfd79a9f0a9ff2b3b509d0f3c49b07a6e0cca3039afbec8902b7caeee101b090c0cd54fd92c92cc1c6d716b5a6bd0c91f0af05d592a70399f39b0188d18979cc9156d1e7268bd516edb30183000701b801bb9f02000601b801a920af210cd506001a01b801be01000501b801b302000cdb2a8709861ef8c4cdeafb12c8a9958cfd08b892db85f306988ddcaeff02e8869eacd101d883df819771949fbdc933b7dfe1e71eee9fedf10aa4dff9fb09d5bbd4b508cda1e89d039cbec6e702ef8ba2df01dca0aeb970bfcdbf3ea8c9ad23adcbc766000901b801e29cdb03000601b80191e756d1e7269ddb16f89d0b000701b801bcf102000601b801c720af210cdb06001a01b801b20102000011a102000ce52a9109861f90f0babec512d6f6d6a5c308bee4bebfcd069cfcf28cc102eaa1bfbfef01d9add9a6a971eda2caf733e09badd91f86c3cecf0aacebefc509dd899a8b08d4849aa3039f8388d902f1ac88e101ddcdd28771988e8164000501b501c9e9c303000901b501e5fce503000501b50189fdd956d1e726bbe5178aa30c000701b501bfcf02000501b5013ff920af210ce507001901b50111a001020000000cf92aa509861fc1c893e5d912f491d8d6cf08cc8885b38106a6db9dc7c502eed881e6ab01dc81cdf0cd739fa8e5d334b192c5bd1fb78b908b0abd83dad909eca4a5b708e1c8feaf03a48c8cbd02f5edd4e501e0a899a372c98f853ea8c9ad21feaacf10ffb6f508f3c1ab04edbcf902b6e3a3018bd5bd56d1e726f7f917aeaf0cb0a106bee103c58b01e2c976d740dd20af210cf90ae509cd0983038101e701a5694d372321150f0b070503011310fd010101b900370101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1381,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block45 (.nil))
      24 2034 0xbcb28f709861c9a80b19deb10f6809dc58d0c8b92b9d5f707d8c5f693e305d28089ecaf02c897a7b1a101c4f4b19dc76792a5fd992ef185d0971c90d096c109b09adceb08e7f8cfc507ebe5e4ad02f7fdc59702cecccc8f01e1cba9c15e000501d80142f5dc83229786a512a08dbb09c7d6a504f180f302cdddad7d80976f9f8f22eccb20b9e514f4ad27000701d80195c101c9d169cf39f71ce7230bcb0e001901d8011487010100001e01152018090a02030f20010c0903011017000b059601cf28fb09861ca3dedcd8ef10fbec84b5a90c8fa8cca68b07db99eade8705d3f9ac91e302c988ce9fad01c5b8aef99b67b5f482c52f819dbbab1c9aaba3cd09b3b98bef08eafe858107eec0abc902f8ffacab02cfc08ec301e2999acd5c000601d9018ce9a722a2ece112a6b3ff09cafce104f2d8d702ced0c97dabab6fc5c322f8cf20b9e514fbc926000701d90196cd02000601d9018b1ce7230bcf06001a01d901fb01010000080b04010e20020513150330150201011016000801d501f702000bd128fd09861ca8cdf2b6b110fee1f7edb70c91b3d5ce9507dcc3e5839905d4f5fda4bd02c9c1a1d6b301c5daade78567c7db859b2f89a9b0f51c9f98ea9309b588a3b108ecc0dfdf07efedcf9702f9c09ff502cff9efdd01e2c0939360000601d50198aff922a8dfff12a9c7a109cccfff04f3c4c902cf8a977dc0f56fd8dd22fed120b9e514ff9726000701d501979302000601d501951ce7230bd106001a01d501f601020000080a182e610d201e0a03010911000801e90113eb02000bd5298109861cb2ac9df1b51184cddeddd30c95c9e89ea907df97d9cdbd05d6ef9fc9f102cab2c8c4bf01c69eabc2d967eba98ac72f99c19c891ca8f3f79f09b8a6d2b508efc6959b07f2c896b302fac2878902d0edb29101e38e849f61000601e801afbd9d22b4c6bb12afede509cff6bb04f59cad02cffdb37dec896fff91238ad520b9e51586b326000701e801989f02000601e801a91ce7230bd506001a01e801ea0102000017030118060c0648210b0202090e2012100000000c1a131f050a26210b01030125000c04d101db298709861cc0f9df89fb118dafb985fd0c9beb8496c707e395c8bcf305d9e59381ff02cbdcc2e9d101c784a88c9768a0de92c92fb1e4fce71cb7bccaf109bd9498fb08f48ea5b507f6d0819d02fc84e1e702d29ad5df01e482edf15c000501c10143d2919322c6a09512b9a7cb09d4f09504f7e08302d1aa9d7eace770b8df239cdb20b9e515919d27000701c10199f102000501c1013ac71ce7230bdb07001a01c101d90101000013b902000be7299309861cde94e1bb87119ef2edd6d10ca8adbc878307eb91a69bdf05dfd0f9f29b02ceb0b7b3f501c8d0a19f93698bc8a2cd2fe2acbea31cd4cdf29509c6efa68708fd9ec5e907fedfd6f102ff8a97a302d4f59cfb01e5ecc19566000601bb0197b8ff22e9d3c912cc9b9709dee3c904fce7af02d483f17faea371abfb23c0e720b9e515a6f126000701bc019d9502000601bc01831ce7230be706001a01bc01b801020000139902000bf3299f09861cfbafe3ec9311b0b6a2a7a507f38d83facb05e5bce0e2b702d184abfe9901ca9c9ab28f69f6b2b2d13092f3ffdf1cf1df99b909d0cab3930986aee69d0886efacc503828fccdf02d7cfe49701e7d694b960000501cf0144dce0eb238d86fd12df8ee309e8d6fd0581eedb02d6ddc50180afdf729f9723e4f320b9e515bcc528000701cf01a0b902000601cf01bf1ce7220bf306001a01cf0198010200000626180e22161702010c09040c12000a0693010bfb29a709861d8eecbae29b11bc8df087dd07f8b4ed8f9305e9afa5ad9f02d2e6f9dab101cba495e9b76abdcebda930b3a3d6871d8595b3d109d787919b098cb9d195088ca4bafd0384939b8702d9b6e8ff01e8f1f6d157000601bc018afbb323a4d3f512ebdbeb09efa3f505859ea302d8c3fd0181868772ebff23fcfb20b9e515cafd27000701bc01a2d102000501bc013be71ce7220bfb07001901bc0113830101000012e702000ae529b309861dac87bd93a711cdd1a4d8b10880b0caedff05ef9b8c9dbb02d5baeea4d501ccf08efcb36ba8b8cdad30e3eb97c31da2a6daf509e0e29ea70995c9f1c90894b490d1038798d0c302dc91b09b01eadbc9f561000601bd01d0a39f23c887a912fecfb709f997a9058aa5cf02db9dd1018287c373df9b24a18720b9e515e0d127000701bd01a5f502000601bd01a31ce7220c8706001a01bd01e60102000001070081000c8d29b909861dbad4feabed11d6b2ff80db0884aeb9ddb505f290ffd5c902d6e4e8c9e701cdd68bc5f16bddedd5af30fc8ef8a11db0efaec709e5cfe4ed099a9281e30898bbfbbb0388dbaba102ddbed3e901ebd0b3c761000501da0145f2f79523d9e1831388899d09fe9183058ce9a502dccabb0182c8a17498e924b38d20b9e515ebbb28000701da01a7c702000601da01c120af220c8d06001a01da01d7010100000103070007010101193a1a5202162c140a150301160e000701c10112cf02000c9129bd09861dc4b3a9e6f111dc9ee5f0f7088782aea7d905f48aa1fafd02d7d68fb7f301ce9a89a1c56c81bbdadb318ca6e3b51dbacabbd309e8ee93f1099d97b79f089b96c2d70389dd92b502deb2969d01ec9ea4d30185c4d485468a84b923e5c7bf138eafe10a81b7bf058ec18902ddbdd70182f3b574bf9d24bf9120b9e515f2d70cb0a106bee103a8d301e2c976d73cd520af220c910ae509cd0983038101e701a5694d372321150f0b070503011312ce010201ba002b0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1381,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block46 (.nil))
      22 2131 0xb8f28bb09861b87f9a5a8af109eaf96b1e90bccc6a2a3cb07b0dba1b9c705b4e587bba303eeece0e19902baf3e0bded02a8f4ba878f01bcf8d3bedb62fc93ad852cfea088eb1afef9d28d08ffd39baf08baa7adc107c397b88902e8e2b9eb02c187e88301d8bb898d62b28fe3409b94e720e685a111c1cbbf099695a104d7dc9702c09d8977f8eb6adf8321b88f20b9e5148889098fa705e3a903858d019e000601cd01cb1ce7250b8f06001a01cd01d101000503b101c302000b9328bf09861b91d7d0e3b310a49afda2850bd0dcb4f3df07b3af9683eb05b6dea9e0d703f09ee6fbf502bbe587abf902a9dfa4979301bdbcd19aaf639fe1b2b12d8eb7f3ff1b88d4df990982f1cab308bdace2fd07c5f1ffa502e9e4a0ff02c1fbaab701d988fa996c000601e401b2a28b20f1ebdd11c7f2830999bbdd04d9b3fb02c190a578a3ff6b85b721c49320b9e5148fa50992cb29000501e4019901000601e401df1ce7250b9306001a01e401c2010200000b010f0d17014813050c070201010114000d0797019528c109861b96c6e6c0f510a790f0da930bd2e7be9be907b4d990a8fd05b7dafaf3b103f0f7ea89a302bc9ddae2ff02aa94d99f9501bdded0889963b1c8b5872d96c3e9c91b8dc2a5df0984c0e1f508beefbddb07c79fa2f302eaa594c902c2b58bd101d9aff2df68000601c701bde8dd20f7defb11cb85a5099b8efb04da9fed02c1c9f378b9c96b98d121ca9520b9e51492f309949d05e3a90386df2f000601c701e91ce7250b9506001a01c701bb0101000015ad02000b9928c509861ba0a591fbf910acfcd7caaf0bd6fdd0ebfd07b7ad84f3a105b9d49d98e503f2a9f0a3ff02bd8f81d18b01bea2cde3ed63d596bab32da6dbd4dd1b979db2eb0987df90f908c1f4f39707c9f9ea8f02eba6fbdd02c3a8ce8501d9fde3eb6c0006028201d4f6812183c5b711d1abe9099eb5b704dbf7d102c2bd8f78e4dd6bbf8521d69920b9e5149a8f0997c105e3a90387eb2f000502820137fd1ce7240b9907001a028201050aa6010713180118130101020b081e0d0c0e0000000f0c090b15190f17300b0d1d00090280011904010e161807011803013018010e0f000b01ea019f28cb09861baef2d394bf10b5deb1f2d90bdd9eece49b07bbaaf3e2d705bcca90d0f303f4b4f9cc8902beb8fbf69d01bf88caadab648acbc2b52dbeffb5bb1ba5e686bd098cccd7bf08c6bd83b107ce81d4f902ece9d6bb02c4d5f1d301daf2cdbd62000501ea0140f7c9f721959f9111dae5cf09a3af9104debba702c3e9f979a5bb67cbe121e89f20b9e514a4f9099cb705e3a90389bd30000601ea019b1ce7240b9f06001901ea011597010100001811130b170d1402330d010b0c0000001202193a1c0603011d0f03020c23000b01de01a728d309861bc2afaa8ac710c1b5ffd3910be5cb9284c307c0d2dcf79f05c0bcd59bdb03f7998681c102c09bc9d2b501c090c5e4d364d1e7cd8d2ddfaf8be31bb99ca0d5099389b5c708ccc7eea907d3b6e3b102eeeda4e302c6bcf6bb01dc8eafd562000601de01a5e4bf21acec8911e7b2d709a9fc8904e1eaef02c5d0b179fbe367cbe12280a720b9e514b3b109a2ff05e3a9038bd52f000601de01c31ce7240ba706001a01de01fb01010000680b280d18150201062503020f0405011016000a07e5010bab28d709861bcc8dd5c5cb10c7a1e6c3ad0be9e1a4d4d707c3a6d1c1c305c2b5f7c18f03f8cb8c9c9d02c18cf0c0c101c0d4c3c0a764f5b5d2b92defc6f6f71bc2f7ade10996a7e4cb08cfcda3e507d691aacd02efef8bf702c7b0b8ef01dcdca0e163000601dd01bcf1e321b8d2c511edd99b09ada2c504e3c2d302c6c3cd7aa6f767cbe1228cab20b9e514bacd09a6a305e3a9038ce12f000601dd01d71ce7240bab06001a01dd01ed010005039b010d26010c0206040a0d300811010e0e000706890114e702000bad28d909861bd0fceba38d10ca97d9fbbb0bebecadfce107c4d0cbe6d505c3b2c8d3e903f9a48fa9cb02c1c5c3f7c701c0f6c2ae9165879cd58f2df7d2ecc11bc7e4f4a70997f6fc8d08d18ffec307d7bece9b02f0afffc102c7ea9a8901dd8399a767000601be01c8b8b521bec5e311f0ecbd09aef5e304e4aec502c6fd9b7abcc167cbe12292ad20b9e514be9b09a7f505e3a9038da72f000601be01e11ce7240bad06001a01be01e601000602ff01b328df09861bdfcaacbbd310d2f9b4a3e50bf28dc9f4ff07c8cebad68b05c6a8bc8bf702c2efbe9cd901c1dcbef7cf65bcd1dd912e8ff6cd9f1bd6adc7f9099ce4c2d308d5d88edd07dbc6b98502f1f2da9f02c997bdd701ddf882f95c000501c10141eb8cab21d09fbd11faa6a309b3efbd04e6f29b02c8aa857afd9f67cbe122a4b320b9e514c98509aceb05e3a9038ef930000501c10138ff1ce7230bb307001a01c101d30101000014ad02000bbf28eb09861bfce5aeecdf10e4bce8f4b90bfed081e5bb07d0ca98b4f705cc94a2fc9302c5c3b2e6fd01c3a8b88acb66a7bbed952ec0be8edb1bf3beef9d09a6bfcfdf08dee8af9107e3d68ed902f4f88fdb02cbf284f301dfe1d69d66000601be01b0b49721f3d2f1128d99ef09bde2f104ebf9c702cb83d97bfedb67d9bd22c8bf20b9e514ded909b6d705e3a903929d2f000601be01bb1ce7230bbf06001a01be01ac01020000000bc928f509861c95919bc0a910f38aaa8cff0c8987b0aded07d79bfbeed105d183b8d9d502c7ded3fa9b01c4d2b2afdd6780befac32ee8f9dacd1c8be2cffb09aecbc5a908e6b5f4e707eab8c0df02f7bcd1cd02ce92eaf501e1a4b0fb0185c4d48542ea95b122919387129cfa9909c6838704f0958102cda3df7ceacd68b3db22e6c920b9e514f0df09bef105e3a90394fb01c9d169cf39ed1ce7230bc90ae509cd0983038101e701a5694d372321150f0b0705030113148d010101c100290101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1381,2,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 205 0xfff0200050601f50100051c01ed021327290b0b01020a0e1c040509030e050200000fe51700051d01cf023406074a05172f01010908080c050fcd020300000fc71800050601c30100050601bf0100050601b10100050601a5010005060197020100000f8f02111b040f090e1b020401130104150f0d10050f8d1c00051d01fd0100051d01ef02411b0411031c1701040804090c050eed020300000ee71800052001e302040d020405100424210101110804140d0b0112050200000ee1020100000edd02012300450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1381,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block48 (.nil))
      35 230 0x11e90200051d01dd0234180c060b060118230a03010c0511db1200052d01d90100050601d10100054001c50215010501170139080601081011040309080302010101160511c31c00051901c1020b01090712021c141c38010807010e0511bf0203000011b50201000011a32000050601ff0100050601f50100050601ef0100051d01eb0261070c032d030506090204010c0510e90203000010c51800050601bf0100050601bb0100051c01ad0207301e050605021024080109010f00071c019b020100001097020402013113790429070408010a020e05020000108902011f00430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1381,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block49 (.nil))
      36 306 0x149102010000148b0800056b01ff021c1617020504100f0206151c02170e0513fd1400051901f9020e0406121e14040c0c0f032016010e0513f71400051b01ed0211051a0c1c0e0c063002070b02011000053f01eb0203000013dd021a0e14180a2004010116022401040701100502000013bb1f000506019b02010000138702040d1f150318150318180e0502020101100513851c00052101e90100053a01db021101050112041a131c01180612160201100512d91600051901d1022614140f02031818020a020901010e0512cf1400051f01c30100053501b1020a0b1f17010a210301010c1212190e0512af0203000012a70221023a0f040d270f060f020101010e05020000129702010000128d0201000011f1021a1f1a01160204120130010612010e0511ef02035100450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1381,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 251 0xfff0200050601f70100053101ef023c1f0f010101181403010b010505020110050fed02101913052606040204030d0101010e050400000fe72c00051f01cf021d070c0b1204030d220103050c050e050fcd020300000fc71a00050601c30100050601c10100050601b10100050601a5010005060199020100000f8f02100b010b20050c0507110501012c0708050912050f8d1e00051f01fd0100051f01ef020d020518370801080414181601020e050eed1400053901e9020100000ee502080b08121b040c220101141708060e0210050200000ee3020f010107351f021b140103041003010110050ee1020300000edf02013c00450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1381,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block51 (.nil))
      35 228 0x11e90200051d01dd02660b0b0a3a173001061101010c0511db1200052301d90100050601d10100053801c502380a0a013002092803070e010c0511c31200051b01c1020c0e0c0b0d78140416021803070c0201100511bf0203000011b71c00050601a30201000011810700050601f50100050601ef0100051f01eb020a0a08180e3a29050207020d01020e0510e90203000010c51a00050601bf0100050601bb0100051a01ad02141f1b081c0e3306090303010c0f000520019b0201000010990211070b071d0107220202020118140d0601091205020000108902012300430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1381,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block52 (.nil))
      36 327 0x149302000506018d020100001481022a051915031701060b0502120618050c0701120513fd1e00051901fb0220150119010816111120060308080e0513f71400051901ef0210020c13072d1a19160b070107010e0513eb1400053501dd022a0610080f090c0c11070d0b1802070e0101120502000013bd02010000139d02050d3c070a04020c1d210a05139b020300001387020b06120c0b111f011818020b06020301100513854b00051d01e90100053801db02071c161a041f0201181703170c0512d91200051b01d10100055c010d0b180c0c040a0a17061301100512cf1000051f01c30100053501b102300f08010a180b03101f040f06010e0512af0203000012a9020c05060d0c1601170d0c0b0e21100e05020000129702010000128f0201000011f1021d02011811060107091b04010c0c17031601120511ef02035500450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block47 (.cons rankEight1155Head1229component_07Block50 (.nil)))
      25 744 0x16b502010000168d0800050601d50100050601c70100051f01bf021e1e171405110103190b0e030c0b0e0515bd02030000151900057d01159b020b071644030f1b0108190a051599021008012a0430030e0801012508040e0504000014ff020e07150402180e08131f11070c010309100502000014f102171713070b1e02020231020f03020102100514ef5400051901eb021633230105063e010301020103010e0514e70203000014d70201000014b1020122002301010c05980106029c011acdc3a0c6970ffba8ad90c10bb3c1b2c2d307a0e3e5fbef05a98db9daeb03e6c0bbc0f102b5cbf7a9a502a3f3bda6f730000601ec010184d7b391d906000501e6013df5cb88a105001901e10107a6e0cca305000a01dc0102b7caeee105000501d70101bdb1cfad01baf9dc87019880fd9f0187a3b8d70185c4d48560dddbab568af5c354fd92c946f7f6973f90c58f3ea8c9ad32d5d4b52d8be89d2cc1c6d7209f9eb91eb3b2d3450031019e01360af703001a02f501b1010b99024fe8c9e1d2c50af728a3098601b9e0e198e361a6bf8cfd2c9d9185f31ac4d783c508ec9d819708a886ecd907b2f88ce102e2d7cef302bbd2d9cb01d4e7e2c560dddbab3f90c58f209f9eb9119be4a70982aeb904cdcdbf02bae9e175f5f368f8cb20eff720b9e513dce108fbcf05e3a902fec578000501d70136d31ce71d0af707001901d7010b9801030000168902000b8128ad09861ae5ef8d99e11089f5eea9870bbdf8e18b8507a7b5c9b5c905adfccfb8ad03e9fdcb83d702b7e798bcc302a5fec6cf8101bb8adbbdf50185d0e5f5af61ffc29aab3eae9ebfa72cc5ccd1e51adcfae4a308f4a8f6e108afd4b2af07b9dabee702e59c90e502bdf3bfcd01d6aabda361b69bed3fcaa6a920bcdecf11abc4d1098acecf04d1e8f902bd89e776e1e569d8cd218e8120b9e513eee70983e905e3a90381a301c9d169cf37851ce7270b810ae509cd0983038101e701a5694d372321150f0b07050301131688010b8f020301de000b0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block54 (.cons rankEight1155Head1229component_07Block53 (.nil)))
      25 208 0x16b702010000168d0800050601d70100050601c70100052101c102090e02041417013015021e0f02010101100515bd02030000151b0005019001159d02051a070e031815020b0b170402080b0410051599020c4416021215091a07010602060126000527011581022210140404111a01181107010c0514ff020809090a0a1b0d0c3018020708080e0504000014f3021a04322508010215011f050706020e0514ef3c00051901eb020b072f3111041a010909020201020e0514e70203000014d70201000014b1020122002f0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1373,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2051 0xdd92afd098613f1c2c0afd7098586faacf906d0c0eae59d0381d7d3b9d301e7b4cbd5e5799bc68ebb378cc2e3d52187c1d5b30b82c0c7910aadc9d7ff3e000601aa01b9edf2d501eda7d5c378c0f0dd3f8fd9c321f3b0e5119bc6fb19000d01aa0192f3d556d1e72998d918dbcf0c000701aa01c3f902000b01aa01d901001a01aa01fd01000601aa01df2b83098613fa9ddaf9f1098981ef94bf06d3b4c8fdfb038380cfdc9501e899fcd0f379d0d3c8ed37a4d4c4832195ffc2b50b87aac0e70ab28eb7893c000601aa01bbafbd8301ee8fd1a578f5d6bb3fabada522829df311a38cad19000d01ab0193b48356d1e729aadf18e6b90c000701ab01c5bf02000b01ab01df01001a01ab01f501000601ab01f12b9509861494afaad8bf0994f2cdcb9106dc8fe3c8950386fbc4c3db01eaca8fc29d7aeffbf88337ed89e58d21c1b989bb0b95e8ade90abfdcd4a73c000601a501bff49c8d01f0c7c4cb09000501a5013ffea8cb22aee59d11b9dcc30c000d01a50194f58d56d1e729e0f11986f70c000701a501ca9102000901a5011f0df103001a01a501dd010005059e010df72b9b09860998edc2b2d706df83c1e0f30388a4c0e69d01ebafc0bdab7ba589b2b538859bc5bb21cff6f6bd0b9ad2a7bf0ac4a1b3b137000601a801c1b5e6bb01f1afc0ad09000601a80199fcad22bdd2ab11c1a1f50b000e01a801b5bb56d1e729f2f71991e10b000701a801cbd702000b01a801f701001a01a801d5010100000fd102000dfb2b9f0986099bbfbaf7db06e0fbab9c8703899593d2c901ebf38be4df7bc8bd84813895a7b0af21d9cae9e90b9deea3a30ac7a4c88d40000701ac01b6edaf01f1f4e89908000601ac01acb49922c7c5df11c6a5c10b000e01ac01e0af56d1e729fefb1998fd0b000701ac01ccdb02000b01ac01fb01001a01ac01d001000906c301cf02000dfd2ba10986099ce8b79a9d06e1f79ff9d10389cdbd88df01ec94f1b8b97bda96ece7389dada5e921deb4e3bf0b9fbca1950ac8e692bb3a000601a501c2f7b0e901f297bc8f09000601a501b5d08f22ccbfb911c8e7a70b000d01a50195f5e956d1e72a84fd199ccb0c000601a50103cd9d03000a01a5010dfd02001a01a501ce01000606c101892bad098609a4dea0e9a906e7dedcab8d038c9fb5cde301eddfd3aed57cc4b1e1cb38cdd0e6c521fbb0bdc30ba99094c10ad1efd0cf36000601a501c5fac5c501f3e7b3d309000501a50140ecf7d322ea99d511d7f28b0c000d01a50196f6c556d1e72aa98909001701a5018901001a01a501bf01000601a501932bb7098609abab8e95f306eccaa3feff038eb984dcd101ef88cfd1977d9cf2edc938f5eeb1e72293c29df10bb19689fb0ad9b7c4b507a1abbdeb03c8bd96e701f594d7a10184e1d1fd419b83a12382fa9711e4bb8956000d01a30197e1e756d1e72ac79309001701a3019301001a01a301b30100060595019f2bc3098606f2b1e0b0bb03918afda1d501f0d3b1c7b37e878de2ad39a691f2c322b0bdf7f50bbae9fda70ae2c182c909d1f789f903cbc0abc3039ba7d8d301c4f780af7096bb8b48001901aa0198e2c356d1e72aeb9f09001701aa019f01001a01aa01a5010103000701aa019d02000ea72bcb098606f6a1b3a6e30392eca2faad01f1dac8969b7ecdf585c539c6a9c8ab22c3e5decd0bc1a1f4ef0ae8c7ac8109d7ac98b103cdc2b9ab039d8eddbb01c5e5cfb770d5bcb34c001901aa0199b8ab56d1e72b83a709001701aa01a701001a01aa019c01020000010700810f8b02000eb72bdb098606fe80d993b30396aeeeabdd01f3e8f5b3eb7fdbc3cbf53a86d8f3fb22eab5abfd0bce91e3ff0af4d3fef109e296b5a103d1c6d4fb03a0dce78b01c7c2edc771d3bf83560019019e019ae3fb56d1e72bb3b7090015019e011e0eb7030019019e010f8a020005079c010ec52be909860399b990a6f701f5d5bcfde10180d7b8a9bf3abf82aa91238c9affd70bd9b3d59d0aff9f87b309ebd3aec303d58aad9103a3f18fc101c984b7f572c1e1a9440019019e019bfa9156d1e72bddc5090017019e01c501001a019e01fb010006019e01cb2bef0986039ae28cc9b901f6baedf8ef01818cc5e3f13ad7948abf239ad8ecd90bde9dcef30b83e3e6bd09efdb99ad03d6cbf7bf03a59eb38f01c9d7b39b72f182a743001a019801babf56d1e72befcb0800150198011d0ecb03001a019801f5010006019801cf2bf3098601f6feb9a0a30181aff9b5bd3ae79ff5b323a4ace0850be1b9cad70b86e6fb9909f2b5e0c903d7ccfeb303a691f5c301ca8edadf7390c2fb3d001a019801e5b356d1e72bfbcf080017019801cf01001a019801f101010000000ed12bf5098601f7a09ef3fd0181c1d39ea33aefa5eaed23a996d9db0be387c8c90b88a8c5c709f3e3849703d88dc1ed03a6cbd6dd01caaaaec173a0a3a5440019019b019cfaed56d1e72c81d1090017019b01d101001a019b01ef010100000eeb02000ed52bf9098601f7e3ea9bb10181e586efef3affb1d5e123b2eacd870be6a3c4ad0b8babdaa309f6bdcbb303d98ec8e103a7bf999101cae1d68573bfe3f947001a019501a5e156d1e72c8dd50800150195011c0ed503001a019501ea010200000ee902000ed72bfb09860181f6e0d8d53b87b7cb9b23b7d4c6dd0be7f1c29f0b8ceda4d109f7eaef8103d9cf8c9b03a7f8faab01cafda9e773cfc4a33dfaaee51c94db8b10f2e9ed08ecf4b30482fadd02b4fceb019dbb9b56d1e72c93d713adeb0cb0a106b9f902f7b701e1a175ff35d120971b0ed70add09cd0983038101e701a5694d372321150f0b07050301130ee801020198003f0101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1373,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block56 (.nil))
      33 2492 0xcd529f909861ed3899cd9ad12b1ebf7cf9b08adf6f0c6f50690ced2c58902e4d2a5c2a701d5fe96c1b1708b9e89ef32f9bc9be11ec8f0f7870a98a5d2ad09c9e1aca308c999fdb30398cb8ee102edddff9101dbb8b2d76fb7b2c95c000501b80182e48103000901b801dffcd503000501b80187ebe156d1e7268bd516edb30c00080fbb019f01000601b801a92097210cd506001a01b801d301000504a201c902000cdb29ff09861ee1cbf3d58312bac79299b508b1f1e5aebb0693c2b0dde702e5fba1e4e901d6e3c7bcbf70c0abc4a13391cdfc8f1ed7aee4890a9d8fcc8309cea68bad08cda1e89d039a8cd98f02ef8ba2df01dca0aeb96fec98a75e000501b50193afef03000901b501e29cdb03000501b50188ac8f56d1e7269ddb16f89d0c00080fde01f101000601b501c72097210cdb06001a01b501c801000504a2010ce52a8909861ef9e5d9f8bd12c989e9958b08b8bed2db850698adf8b1d902e894f0f3d701d88cc3df817198ecd09f33b9ebc7b11eefc0c4b70aa595c1bd09d5edff9308d4849aa3039ccfaab102f1ac88e101ddcdd28770c497993dfaaee523af83d163000901b501e5fce503000501b5018997b156d1e726bbe5178aa30c000701b501bfcf02000501b5013ff92097210ce507001a01b501b50100050ea9010cf92a9d09861faa99a6bfb112e68f978cb708c5d8adb49906a28587d9bd02ecc88f91b301dadebca48572c9eee89b348aa6ddf51f9fe485930ab5a1acb109e4fde6df08e1c8feaf03a1d4ccf502f5edd4e501e0a899a371f494fd5b000509e701feaacf03000901b801edbcf903000501b8018aedf556d1e726f7f917aeaf0c000701b801c58b02000601b801dd2097210cf906001a01b8019101010000118702000cff2aa309861fb8dbfdbb8712eeeab1d6d108c9d3a29bdf06a4f8e5f29b02edf18bb3f501dbc3ed9f9372fefca2cd34a2b8bea31faea1f2950aba8ba68709e9c2c5e908e5d0e99903a39697a302f79af8b301e190958572a8fadb64000501b5018e8af903001201b501aea356d1e72789ff17b9990b000701b501c6dd02000501b50140fb2097210cff07001901b501118602000602ed01832aa709861fc2b38ce2eb12f4d1ee888d08cca59ae0e306a6f0cfadaf02eee1dea0a101dc87b8c6c773a2aff49934b2c4a9971fb7f5e5c10abda7a1eb09ecc5dac508e8abb0b503a4979e9702f88ebae701e1d5bcf172cc93ef5a000501b80198cb9503001201b801d99756d1e727968317c0b50b000701b801c7e902000601b8018f2097210d8306001a01b801ff01000502e701fd02000d852aa909861fc79ed4b6dd12f7c5cca0eb08cdce9783a506a7ecc48af902ef9a87d6b701dca99e9aa173b489dcff34baca9ed11fbcdfdf970abef59fdd09ee87a4f308e9d8d48303a4d7e1d102f8c89c8101e1f890e772dde0b93dfaaee5229deba366001101af018beed156d1e7279c8517c4830c000701af01c8af02000501af0141992097210d8507001a01af01fc01000602e1019d2ac10986139ab2b6c9d308ddb9eaa1bd06b3bbbcedf102f4bdf8e0bf01dfbee286d97588bfc6c7359b91a0891ff6d7939f0ad29d86b50a809aa19b08f9f7ffab03aade8b8902fdfdaab901e597ffef74b0f7b154000501b201deedd903001101b2018df08956d1e727e49d17efab0c000701b201b4bd02000b01b2019d01001a01b201d501000502e101cf02000da12ac5098613a099f2fb8f08e08be2e6c106b5b3a6a98502f5aecbcceb01e082adae8d75abf3989335ab9d8afd2080ab86cb0ad5b982990a839db5f708fcd2c6c703abdf91fd02fef0eced01e5dda7db74d490c558000501af01e8e18d03001201af019afd56d1e727f0a117f6c70b000701af01b5c102000b01af01a101001a01af01ce01020000000da32ac7098613a38dd193ed08e1b4df898306b6af9b86cf02f5e6f5838101e0a49381e775bdcd80f935b3a380b720859580a10ad787808b0a84df80a508fdffea9503ac9fd5b702ffaace8701e5fffbd174e5dd8f3dfaaee520eddae763001101b2018eb0b756d1e727f6a317fa950c000701b201b68302000b01b201a301001a01b201cb0101000010bd02000dad2ad1098613b1d0a88fc308e881ccb5cd06bb9ae2dac102f880c491ef01e1cd8fa4a976968e8cf735dbc0cbd9209da6e0cf0adf8cf5c50a8ca6f48b0984e29c9b03aee2a6d90381cbb48901e7ad9f9f75bddc813dfaaee52186bba910f2e9ed6a000d01b2018f9bd956d1e72894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201bc0102000010ab02000db92add098613c386dda3f708eff7b684d906c1829f8bfd02fad2bcd6f301e397f19ac57780a981db368be48cb520baa2bad30ae8e0e8f10a95b0b29f098cf1f1ef03b1e5bbb50384a5fba501e8fd96e376a7a7bd3dfc9ae321a495c510f3aa9b6a000e01db019cb556d1e728b8b918a1ef0b000701db01bbd902000b01db01b901001a01db01aa010200000212070e0406041415020130021501011000000017061006022d010119220a030126000d04bb01bb2adf098613c5fabbbcd508f1a0b2a79b06c1fe93e9c702fb8ae68d8901e3b9d6ee9f779282eac13693ea81ef20bf8cb4a90aeaaee6e30a96f1fccd098e9f95bd03b2a5feef0384dfdcbf01e99fead976b8f4873e85b6d921a98f9f10f5ec8160000d01af0190b1ef56d1e728bebb18a5bd0c000701af01bc9b02000b01af01bb01001a01af01a701000504bb010dc52ae9098613d4bd92b8ab08f7ed9fd3e506c6e9dbbdb902fda4b59bf701e4e2d390e177eac3f6bf36bc87cd9120d79e94d70af2b4dc9d0a9eb9f0b3099581c7c303b4e8d091038780c2c101eacd8ea77790f2f93eb3c2a721c1efe11182b4ff61000e01b3019d9156d1e728dcc518b7c30b000701b301bee502000b01b301c501001a01b301990101000001070081000dcd2af1098613e08c8b9ba308fd9190dded06cad9aeb3e102ff85daf4cf01e5e9e9dfc978b1ab99d736dc9fa2f920eac5fbaf0af8ecd3e50aa4c099eb099ab6d5fb03b6eaddf90388e7c7a901ebd7ddff77d7a5a13ed8b1ff21d5d6c9118cbc976b000d01d90191f2f956d1e728f4cd18c5fb0c000701d901c0ed02000b01d901cd01001a01d9018d01010000150901010319110d0c36130401190e0000000518121d016013040a17131203010e26000a01b6010dd32af7098613e8e7a5e5bd09818c85c5b306cdcd8cccbf0380aed7979101e6cf9adad778e6b8d48936f4b183a720f983e8b10afdd6cdbb0aa984f8f5099ebec0e503b8aca8a7038a94eaf701ecbfd9e1788c8aff3ef485e121e4c3d7119481c908ecf4b30482fadd02b4fceb0192b3a756d1e72986d318d0e50cb0a106b9f903c2b301e1a175ff35d12097200dd30add09cd0983038101e701a5694d372321150f0b07050301131085010101ac00390101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1373,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block57 (.nil))
      27 2267 0x1a0a040c4904011a180e0203030101011011000b0de9018d29b109861da4e9898da511c9a5b8d4e307feb3f6ecad05ede1e89ca102d4e6d2a48f01ccbdcafc896b8dfccd9730d7e797b91d9b8adaef09deae9ea50993a8b7ab0898bbfbbb0386b892b902ddbed3e901eaa1d7ef56000501bc0145f2f79523bfa4cb1388899d09fe91830589859d02dccabb0181e7b97498e924b38d20a1dd15ebbb28000701bc01a7c702000601bc01c12097220c8d06001a01bc01ef01000504c501e702000c9129b509861daec098b58911cf8cf5869f088185efb1b105efd9d1d7b502d5d7a590bb01cd8196a3bd6bb1b09ee330e7f382ad1da4dece9b09e1ca9a890996abcc87089b96c2d70387b999ad02deb2969d01eaef8f9b5a000601d0018a84b923cb82a7138eafe10a81b7bf058adbe102ddbdd7018292ad6dbdb324bf9120a1dd15f2d727000701d001a8d302000601d001d52097220c9106001a01d001e6010200001a060112090a262e022d03010c12000804cb01d902000c9729bb09861dbd82efb0df11d7e88fd0b9088580e498f705f2cdaff09302d780a1b2fd01cde6c79ecb6be6bdd995318084e2db1db39cbb9d09e6b493df099af0ab91089f9eadc10388fae3db02dfdfb9eb01ebe3a29d5a000601b901acd8af23dccef11397e9c70a86b199058d9dc702deeac10182d2db6df3c524d19720a1dd15fdc127000701b901aaa502000501b9013cf32097220c9707001a01b901d801020000000c9f29c309861dd0b18e80a711e3b788b3b1088aa4d5a2ff05f6bd82e6bb02d8e1c78bd501ceedddedb36cada4fcad31a09cb8c31dc6c4a1f509ecec8ba709a0f6d4c908a4d3bbf9038afcf1c302e1c6bed301ecfe90f55d000601bc01daf2f723f48aa913a4b6cf0a8cfe910590cacf02e0d0f90183a8c36ebbdd24e99f20a1dd168bf927000701bc01acbd02000601bc019b2097220c9f06001a01bc01c50101000012bd02000ca329c709861dda889da88b11e99ec4e4ed088cf6cde88305f8b4eca1cf02d9d299f88101cfb1a994e76cd0d8cdf931b0a8a3b71dd09895a109f088878b09a3f9e9a508a7ae8395038bfdf8b702e2ba818701edcbc8a160000501d60146f2809b23ffe88513aadd930a90a4cd0592a19302e1c4950183d3b76edfe924f5a320a1dd16939528000701d601adc902000601d601af2097220ca306001a01d601bc010200001f0401220c02181304191305090a020201011218000706930112ab02000cab29cf09861dedb6bbf7d311f4edbdc7e508929abef28b05fca4bf97f702dbb3bfd0d901d0b8bfe3cf6d97bff19131d0bff99f1de3bffbf909f6bffed309aa8092dd08ace391cd038e80869f02e4a185ef01eee6b6f95b000601bd01a09ae32497a3bd13b7aa9b0a96f1c50595ce9b02e3aacd0184a99f6fa881258dab20a1dd16a1cd27000701bd01afe102000601bd01d72097220cab06001a01bd01aa010203000801bd01af29d309861df78dcb9fb711fad4f9f9a10894ecb7b78f05fe9ca8d38b02dca492bd8501d0fc8b8b836dbaf3c2dd31e0cbe4931ded93efa509f9dbfab709ad83a7b908afbdd8e9038f818d9302e594c8a301efb3eea556000501bd0147b7a88724a3819913bdd0df0a9a98810597a4df02e49de90184d4936fcc8d2599af20a1dd16a8e928000701bd01b0ed02000501bd013deb2097220caf07001a01bd01a10101000001070081000cbd29e109861e98fec0ead5128eff8da6b3089e8b9da8dd0684ffd9e29102dfaeb4b89f01d2e8d2d4f96eb6e8a0a73298f59aa91e8ef9c2ff0a84fdebd509b7ceaffb08b8fad28b0392c4e5a902e8a8f0d901f1c2efff61000601b9018896c524cc899b13d3d7cd0aa5ded30f000501b901e7b18b0185eaa970cab725c3bd20a1dd16c28b13000701b901b4d702000601b901b12097220cbd06001901b9011283020006039301c129e509861ea2d5d092b91294e6c9d7ef08a0dd95ede10686f7c39da502e09f87a4cb01d3ac9dfcad6eda9bf1f332a981859d1e98cdb6ab0a8899e7b909bad1c4d708bbd599a70393c5ec9d02e99cb38d01f290a7ab56000601da019fa3e924d7e6f713d9fe910aa9858f0f000501da01e8a4a70186959d70eec325cfc120a1dd16c9a713000701da01b5e302000601da01c52097220cc106001a01da01fb010100000a08032401121d0118160403060e0e00000008180a0b0d74111015250a22000a05d8010cc729eb09861eb198a78e8f129dc1e4a28908a4d88ad5a70689eba1b68302e1c883c78d01d491cef7bb6f8fa9aca532c192e5cb1ea78ba3ad0a8d83e18f09bf96a3e143000701b40187b6cb01f384baad08000601b401c1f7df24e9b3c113e3b7f70aadfee90f000501b401e9d1910186d5cb71a4d525e1c720a1dd16d49113000801b401b501000601b401e32097210cc706001a01b401ef01000601b401c929ed09861eb683eee28112a0b5c2bae708a68186f7e9068ae79693cd02e280acfda301d4b3b4cb956fa183958b32c998db851eabf59d830a8ed1df8109c0d7ee8f42000601b40195c7fa8501f3ab968309000601b401cdbeb124efa2af13e6cb990aafd2870f000601b4018adf0186eb8571b6db25e7c920a1dd16d7df12000701b401b7fb02000501b4013eed2097210cc907001a01b401eb01000601b401cd29f109861ebfdafe89e512a69cfeeca308a8d2ffbced068cdeffcee102e2f0ffe9cf01d4f6fff2c96fc4b6e6d732d9a4c5f91eb5c990af0a91eddae509c3db82eb07a1abbdeb0396c980f901f3f8cdaf0184e1d1fd48e4cbd524fb808b13ecf1dd0ab2f8c305d0f8cf02eafdfb018795f971dae725f3cd20a1dd16defb7e000701b501b98702000601b501812097210ccd06001a01b501e301000501b5010cd329f709861ece9dd585bb12aef899b6bd08accdf4a4b3068fd2dde7bf02e499fc8c9101d5dcb0edd76ff9c4a18932f1b6a6a71ec486fdb10a96d7d4bb09c89fe1f508c7ecd9e503988acba702eda49df701db95dee16fa5e5ff3dfaaee522fda08710f2e9ed08ecf4b304df9cd302b4fceb0187d6a756d1e72685d316e9e50cb0a106b9f903bad901e1a175ff3f9f2097210cd30add09cd0983038101e701a5694d372321150f0b070503011311d7010101b200330101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1373,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block58 (.nil))
      25 2378 0x2042506012d02012f0d010702010101100000000c0163110745011733080e1b0c21000b03b501ad28d109861bbcbe99d2c510bdf28fb1c30be388afc7f907bf85a9f3cd05bfa68590c103f6adbac2d302bfd78dfbef01bfe7bbcaa964bca5a6f72dd5cb91d91bb3ad8acf09918f83c508cadcc68b07d7bece9b02ee9eecd902c7ea9a8901dbdfa7cf62000601c701c8b8b521a5dbab11f0ecbd09aef5e304e0e8bd02c6fd9b79e1d966fef92292ad20a1dd14be9b09a7f505e3a9038da72f000601c701e11ce7240bad06001901c701158502000503af01f102000bb328d709861bcb80f0ce9b10c6cda9fbdd0be9a4f9b3e707c3809edb9305c299e3a99f03f8b6fde6cd02c1808a9eb101c0ccecc5b764f1b2e1a92deddcf2871bc1eaf7d10995f8fd9b08cfa1a59507dbc6b98502efe0b78702c997bdd701dcd3bad166000501e80141eb8cab21b7a7f511faa6a309b3efbd04e3aaa302c8aa857aa28766fef922a4b320a1dd14c98509aceb05e3a9038ef901c9d169cf38ff1ce7240bb33c001a01e801f001020000021a30050e04170116100b010c0000000703090c1b180a0e10081805070902021026000b069301bf28e309861be8869ec5c710d883df90910bf5de8d8bc307caf688aa9f05c8819fdadb02c3d282e3b501c297cebbd365dbcdd68d2e9e80b2e31bdee6d1d5099fccf0c708d8aae3a907e3d68ed902f2e3cbe302cbf284f301debbe0d55c000601c101b0b49721dac189128d99ef09bde2f104e8adef02cb83d97ba2e36eabf322c8bf20a1dd14ded926000701c101929d02000601c101bb1ce7230bbf06001a01c101c90101000014ab02000bc928ed09861c80a084e98110e6c6b68be70c808dddbfa507d1c2f5d6e905ccece7aecd02c5ebd1f2a301c3c0cade9566b48ee28b2ec69dfe851bf6f8b28309a7d2e68108dff2d78f07eab8c0df02f5a69d8502ce92eaf501dffdab8366000601be01ea95b121f7ebaf129cfa9909c6838704ecc69902cda3df7c8e856f8bf522e6c920a1dd14f0df26000701be0194fb02000601be01ed1ce7230bc906001a01be01aa01000609ac01cb28ef09861c858bccbcf310e9ba94a4c50c8297a0e39f07d2ebf1f9ab05cde8dc8c9702c6a3fba8b901c3e2b0b1ef66c5e8caf12ecea3f3bf1bfbe2abd909a9a0e3f308e1b4a1bd07ebe5e4ad02f5e6e0bf02cecccc8f01e0a486d95c000501be0142f5dc8321fdda9d12a08dbb09c7d6a504edb1bb02cdddad7ca3bf6f9f8f22eccb20a1dd14f4ad27000701be0195c102000501be0139f71ce7230bcb07001a01be01a3010006039401cf28f309861c8ee2dbe4d710efa1d0d6810c86aaa7ab9307d5bdeabeaf05cfe0c5c7ab02c794ce94e501c4a5fbd9a366e99c9cbd2edeafdeb31c85b69f8509acbcdfd708e4b7b69907eec0abc902f6e7e7b302cfc08ec301e0f1be855c000601d6018ce9a72289b7f912a6b3ff09cafce104ef87ff02ced0c97cceb36fc5c322f8cf20a1dd14fbc926000701d60196cd02000601d6018b1ce7230bcf06001a01d601970101000015030218120105481813020201010e14000a0ad2010bd128f509861c93cea3b8c910f295aeeedf0c88b3eacf8d07d6e6e6e0f105d0dcbaa4f502c7ccf7cafb01c4c7e1acfd66faf685a32ee6b5d3ed1c8aa098db09ae8addc908e5f980c707efedcf9702f7a8aaed02cff9efdd01e19899db5d000601be0198aff9228fa6e712a9c7a109cccfff04eff3a102cf8a977ce3ed6fd8dd22fed120a1dd14ff9726000701be01979302000601be01951ce7230bd106001a01be01910100050698010bd528f909861c9da5b2e0ad10f7fceba09b0c8cc6f1978107d9b8dfa5f505d2d4a3e08902c8bdcab7a701c58bacd4b1679ea9d6ef2ef6c1bee11c93f48c8709b1a6d9ad08e8fc95a307f2c896b302f8a9b1e102d0edb29101e1e5d1875d000601db01afbd9d229b84c312afede509cff6bb04f1c9e502cffdb37d8ee16fff91238ad520a1dd1586b326000701db01989f02000601db01a91ce7230bd506001901db01148501010000180d0408430513051a0d030501010e15000507be0101070081000013f502000bdb28ff09861cabe889dc831180d885eab50c92e3bb82ef07ddb3d48dbb05d5c881f8e702c9e6c6d9e901c5f0ddcfbf67d3b791a12f8ed39f8f1ca2b1f98909b690d38308edc0f4ad07f6d0819d02f9eafc8f02d29ad5df01e2d9e48967000501c10143d2919322acd18d12b9a7cb09d4f09504f48bcb02d1aa9d7dcf8f70b8df239cdb20a1dd15919d27000701c10199f102000501c1013ac71ce7230bdb07001a01c101f40102000013d302000be7298b09861cc8edb7d3af11928ebafee90c9f9ccedacb07e5a9bddcc705dbafbeaaa302ccb8bf9eed01c7bbbfc5db68bdd286852fbef6dfeb1cbfadd38d09bfe4c6af08f6cab2c107fedfd6f102fcee90eb02d4f59cfb01e4c28a8d66000601be0197b8ff22cfeaa112cc9b9709dee3c904f98f9702d483f17ecfeb71abfb23c0e720a1dd15a6f126000701be019d9502000601be01831ce7230be706001a01be01d201000504b3010bf3299709861ce5f2e5cadb11a3c4f0939d0cabd5e2b2a707ed9fa7abd305e196fadbdf02cf8ab7e3f101c986a1bbf769a7ecfae92fef9aa0c71cdca9ad9109c9b8b9db08ffd3f0d50886efacc502fff1a5c702d7cfe49701e6aab0915d000501b80144dce0eb22f383b512df8ee309e8d6fd04fe92e302d6ddc57fd0c7729f9723e4f320a1dd15bcc527000701b901a0b902000601b901bf1ce7230bf306001a01b901b1010100000009cd299f09861cf9a1849aa311af93e8f69507f2c398b5db05e586cdd28702d0ebddbcc901ca8db88adf69eed49e81308fb1f6af1cefd193e909cff0b1a30985da9a8d088ca4bafd0381f3b3af02d9b6e8ff01e7c59ee95d000601bc018afbb3238abeed12ebdbeb09efa3f50581bfeb02d8c3fd0180a6af72ebff23fcfb20a1dd15cafd27000701bc01a2d102000501bc013be72097220bfb07001901bc01139d0101000012ff02000c8729ab09861d96a6b291cf11c0ca9e8ac907fab98284e705eaee8a83c302d3bdd681cd01cbd89a80fb6ad8ef92e530bfd5b78b1d8ccceded09d9c4a4cf098ee3d8a10894b490d10384f6c88b02dc91b09b01e9adc4ed0184e1d1fd45d0a39f23add88112fecfb709f997a90586c3b702db9dd10181a78b73df9b24a18720a1dd15e0d10cb0a106b9f903a5f501e1a175ff3ca32097220c870add09cd0983038101e701a5694d372321150f0b070503011312fe010201c0002f0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1373,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 189 0x1087021311230122070501110e120d0a020e050200000fff1800050601f70100050601df0100050601d70100050601d30100051f01d1020f062e081f020201180b0c0b0e010e050fcf1400052b01c10100050601b50100050601a7020100000f9f021d070f1908110715011a181701010e050f9d020300000f8d02040d0718090a041913020320140d070110050f8b020300000efd3b00050601f70100050601f30100050601f10100050601ed020100000eeb02010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1373,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block60 (.nil))
      35 156 0x11f3023007111821080402011810060608010a0101120502000011ef1c00050601e70100050601db0100050601d70100050601cb0100050601b70100050601930100050601890201000011830700050601ff0100050601d70100050601d10100050601cf0100050601bf0100050601ad0100051c01a902660e27010c3018180607040205010e05020000109b02010000108f02011f00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1373,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block61 (.nil))
      36 249 0x14a702000506019b020100001495021511150c2a040201160a0f01020a0c01100514930203000014892200051f01f7027105110717020d23191802040c070e0513f50203000013d51a00050601b50100050601a10201000013810700052301f3020f03050101183009030c12060e0a0c0b0101120512f11800051d01e90100051d01db0246022e0e0c1524010e020c0b0c0512d91200052901c90100050601bf0201000012ad02120703180e09170215300302070801030301120512ab1e00051501a5021f1301040616142a0e110a0512a302030000128702061003060c20151f270603010c0512850203000011ff02012f00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1373,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block59 (.nil))
      22 2291 0x17a5020004000601de011a8e9e8686bd0fd5abd0b78b0b98b1b9b9d1078fc2b0998518000601c60103ddbb93939b06000601c001029ebd8bbedd06000601ba0101829be2a89306000501b4013ce2a5acab05001901af01050398014c01aa012801001b01aa0117a4010bd5024eaada9293b70ae528890986059cb99ae7d902afebbaddd701b6a6f085815fbf83ea9f2bb3f68db11a85c6eeb708d797cfbd0894a3d19307a6e0cca302dc8bf0b102b7caeee101d0edc3b75ef7cd993ea8c9ad1fd2c4b310ffb6f508f3c1ab04c2d2f502b6e3a373ddb167cbe120b9e520a1dd13bca308eced05e3a902f9cf0185000502900135f91ce71f0ae507001a03ae01d201040000090346190d08043d080e000a03b401d502000300060280011ab9e68af9bf0fefbda095d90bab8796fd9b079bb38ecfd705a594b5b1f303e3d7dcff8902b3e6afc59d02a29b84cc9f30000601d0010183f5828bb106000501ca013dc7d6a7b905001901c5010503b4010a01c0010503b4010501bb0101bdb1cfad05000603b4019790a2870187a3b8d709000603b40195feb3568af5c3070039019e012f0af703001a03b001d4010bab024fadb2a0ecbd0af7289b098601b8d782f6ab60deac99b52bfcabaebb1ab180b5bd08e5d5bcbf08a1f1eeb107b2f88ce102e0d0cfbb02bbd2d9cb01d3c9fcbd6095feb33f90c58f2087aa91119be4a70982aeb904ca98a702bae9e1759ebb68f8cb20eff720a1dd13dce108fbcf05e3a902fec578000502920136d31ce71d0af707001a03b501aa010400003e2214040a170c0102180e041e010e14000905a00116ab02000400060287011ad1fff19cf90ffdfff791af0bb5b6e7b0fd07a1fffbfca105a9fffd85e503e792a2baff02b5fffed48b02a4a4c7f09901b9ffff98ed0184eddaed973c000501cb013dffffddcf05001901c60107a1abbdeb05000a01c10102b5e3e9f905000501bc0101bedef2fb01b9ef8caf01989ac4f101889f9ba11400050390013d01a3012e01001b01a30116aa010405170b13020417120608010c054ff5ffd3d6eb0b8128a5098661b6eda5b32ca4c8f9dd1ac99295eb08eddbb1f908a9b9e29707b9dabee702e393a0dd02bdf3bfcd01d58bc6eb60edfda53fcaa6a920a4d4b711abc4d1098acecf04ceb0d102bd89e77689dd69d8cd218e8120a1dd13eee70983e905e3a90381a37e000601e901851ce71c0b8106001901e9010b950104000021010a100a2418190118031003030e150008059b01f302000b8f28b309861af3f0e6e8971092aa8abec10bc3f9beacd307ab9ee1edef05b0e3ae94eb03ebfdea8ef102b98aa0cfa502a798a688f701bbecc6e2e3018696d78fd962b2e282fd2cdcf2aff31aeaf7e9c508f8fda39708b484ead907c397b88902e6d6f8f302c187e88301d79ac8c572000601e4019b94e720cddcb911c1cbbf099695a104d49fbf02c09d89779ff36adf8321b88f20a1dd148889098fa705e3a903858d2f000601e401cb1ce7260b8f06001a01e401f2010200001807042e0318080b0518140d030b010115000c06ed019328b709861afdc7f68ffb109891c6effd0bc88cc4f4c707adf0dab2f305b2db97cfff03edaeeca6ed02b9faf3bbd102a882c0fddb01bcb0928a9762d695d4c92cecfe9ae71af4cbdcf108fc999efb08b787ffb507c5f1ffa502e7d7ffe702c1fbaab701d7e7fff168000601ca01b2a28b20d9ba9511c7f2830999bbdd04d5f68302c190a577cae76b85b721c49320a1dd148fa50992cb29000501ca019901000601ca01df1ce7250b9306001a01ca01e301010000000b9528b909861b82b3bde3ed109b85a588db0bca968898c107af99d6d5b505b3d78cadc903ee87adb2eb02bab39cf1e702a8b7ceb88d01bcd1f7ddf162e7efbdaf2cf58490a11af9b5d6c708fde79ced08b8c9c9e307c79fa2f302e898c3a102c2b58bd101d88edbc76f000601e701bde8dd20dfa98311cb85a5099b8efb04d6e1a502c1c9f377e0a16b98d121ca9520a1dd1492f309949d05e3a90386df2f000601e701e91ce7250b9506001a01e701db01010000160e2e01190f04040710020510030c0d15000a03bf0115cd02000b9928bd09861b8c8acd8bd110a0ece1ba970bcea98ee0b507b1ebcf9ab905b5cef5e8dd03efb8afcae702bba3efde9302a9a1e9acf101bd95c385a5638ba38efb2d858ffb951b8389c9f309818398d108bbccdebf07c9f9ea8f02e999ca9502c3a8ce8501d8dc92f36d000601c701d4f68120eb86df11d1abe9099eb5b704d8b7e902c2bd8f788b9566fef921d69920a1dd149a8f0997c105e3a90387eb2f000501c70137fd1ce7250b9907001a01c701cc0102000015b702000b9f28c309861b9acda487a710a9c7fc84b10bd4c5d8cca307b5e6c481ff05b8c2d481bb03f1c1f2eee102bcccec80d501bdfaf480b363c0b0c9ad2d9da1dbc31b91c7b6f50985ed92a708c091bdc907ce81d4f902eadb94c302c4d5f1d301d9d0a5f56c000501ef0140f7c9f720fcd3a911dae5cf09a3af9104daf9cf02c3e9f978cbc366fef921e89f20a1dd14a4f9099cb705e3a90389bd30000601ef019b1ce7240b9f06001a01ef01b601020000030426021b018812160a0509030c000000090304021b0a0e050d0614042e020f0a1027000a0392010ba728cb09861badfbc2d6ef10b596f4e7a90bdcebe5dc8b07bb8ab58c8705bcb2a6f7e303f4a3f79ed902beae91d9ad01bf828acf9b648797ecc52dbdb9b1ab1ba4ef9dcd098ca589ef08c697e78107d3b6e3b102ecdda2ab02c6bcf6bb01daeb94cd63000601c701a5e4bf21948ee111e7b2d709a9fc8904dea6d702c5d0b179a1ab66fef92280a720a1dd14b3b109a2ff05e3a9038bd52f000601c701c31ce7240ba706001a01c7019901010000158d02000bab28cf09861bb7d2d1fed310bafeb198e50be0feeca3ff07bddcadd18b05beaa90b2f703f5d4f9b6d502bf9ee4c5d901bfc5d5f6cf64aacbbe912dcdc59c9f1baec390f9098fc185d308c99afbdd07d691aacd02eddea99f02c7b0b8ef01dbb8cbf90184e1d1fd41bcf1e3219fecbd11edd99b09ada2c504dffd9b02c6c3cd79cc9f66fef9228cab20a1dd14bacd09a6a305e3a9038ce101c9d169cf38d71ce7240bab0add09cd0983038101e701a5694d372321150f0b0705030113158c010201ca00270101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1373,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 208 0x108902030301161a06120d040205180e130d01010112050200000fff1c00050601f70100050601e10100050601d90100050601d30100051d01d1026204142b010303020b0108010c050fcf1200051d01c30100051d01b702180a0e1428050501013c0c010c050fb51200052101a9020100000f9f022c03010c0c10080c0c15030d0b18031610050f9d020300000f8d0211031606142d01010123101005010e050f8b020300000efd3b00050601f70100050601f30100050601f10100050601ed020100000eeb02010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1373,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block64 (.nil))
      35 190 0x11f302071104022018150201042c09030b0101100502000011ef1a00050601e70100050601db0100050601d70100050601cb0100050601b90100050601950100050601890201000011830700050601ff0100050601d90100050601d10100050601cf0100050601bf0100050601ad0100052d01ab0213040702040a0a140a4002310c0510a9020f0501013d1118161901090703060e05040000109b02010000109102110608110e0901181731040c08010e05108f02034300430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1373,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block65 (.nil))
      36 270 0x14a902000506019d02010000149702021107062f1633050c0106010c05149302030000148b1e00053601f9022523181611060311060112060a0f0e0513f7022610050318170115030d0b06030601070101120513f50205000013d73100050601b70100050601a10201000013830700051f01f3021f052431020416031803110201020e0512f11400051d01eb0100051d01db02220d0b0b1e072803050311050c0512d91200052901c90100050601c10201000012af021d020c050817011811020401152408030104120512ab1e00051901a5020e0f023019150310080d0a0102170e0512a3020300001287020e0d19070c03310104200c0216010e0512850203000011ff02013500450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block63 (.cons rankEight1155Head1229component_07Block62 (.nil)))
      29 238 0x17a90201000016d9021d0401222c1202182e030a0516d70203000016af0269030b0f221815030b0b022f01010e0516ad3000051b01f70215031816022603020530050507050102100515f31600051d01e7020201010101151918561a1b01061802100502120515e51800051f01df0100051f01d10201020a18111f110e100c1f0401020e0515cf0203000015bb1a000520019d02020303020101500f1b162905015f161b011300062001158f020100001589020e0703180b0d180e0a171908040101070301121c00051801f50201000014cd02070c02221852030901020a0502000014ad02011b00370101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block67 (.cons rankEight1155Head1229component_07Block66 (.nil)))
      29 255 0x17ab0201000016db02072802060809075819011e1a1500051901d70203000016af020b06061a2819042c0204010205120e0516ad1a00051d01f7021905252512030102080f0121080302010101120515f31800054701e902121e2008130606162c080a0515e70218010402170712110402330e02030202100515e50205000015e12b00051d01d1021f16391701180208070106010c0515cf0203000015bb1800051c019f0211220d170101181b06070203030f00061c011591020100001589021a4802060b071714050207020d010e1800052001f50201000014cf020c021817190b070608101802070206050102120502000014af02012300370101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1367,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2144 0x108b02000dd92af7098613e6b2d2aec508ffffdfcfab06cce69bba9702fffff59ab901e6b3938fef78d7dfacf136edd9f1bf20f582ddd90afcabc9f30aa7e49bbd41000601ad01b7f6debf01eda7d5c377fdbcd73eecb28921f3b0e51191f6b119000e01ad01a1bf56d1e72998d918dbcf0b000701ad01c3f902000b01ad01d901001a01ad018a01020000108302000ddf2afd098613ef88fd92930983f8b8f0fd06cfd8a9dbb10381a892faff01e7988bb099798ccf8d873785de91c92183b8bddf0b8192e9f50aaca6b5db46000601b101b9b7bcc901ee8fd1a578b284f13f87f6af22829df31199b7c719000d01b20192e1c956d1e729aadf18e6b90c000701b201c5bf02000b01b201df01001901b2011082010204000705d601eb02000df12b8f098614898bfdbcfd098fe2c4d5f306d8aed4beff0385a0ec9cd101e9c6f491977aab9eadc937cdeaf1e721aed9ddf10b8fc8c9fb0ab9ed84b540000601ae01bdf9d6e701f0c7c4cb09000601ae01dac3a122aee59d11affb890b000e01ae01a1e756d1e729e0f11986f70b000701ae01ca9102000b01ae01f101001a01ae01ea01000505d001e302000df72b9509861491e2a8a0cb0993db9df7c506dba0e2e0990386c989fd9701eaabecb1c17ae08e8ddf37e5ef91f121bd8fbdf70b94afe9fd0abeaf9ed340000601a501bfbab4f101f1afc0ad09000501a5013ff687c722bdd2ab11b7bc9f0c000d01a50194e1f156d1e729f2f71991e10c000701a501cbd702000a06f3010df702001a01a501e201000505ca010dfb2b9909860996abd9b8d106dd97c1cbd50387b99de89b01eaef91f1dd7b83adf8c337f5f1fccd21c6ddfdfb0b97c9ffa90ac1b0dae737000701d101baf3cd01f1f4e89908000601d10188b58b22c7c5df11bcbd830b000e01d1018ccd56d1e729fefb1998fd0b000701d101ccdb02000b01d101fb01001a01d101dd01000505ce01010201011236770d1d071305010e0000001e30041a1303021810020210040305011022000a0fac010dfd2b9b09860997d3f7999706de92f181b30387f1a7dddd01eb90e4d1eb7b94fdedf537fdf3b1fb21cbc59dfd0b999789ff0ac2f1b8f137000601ac01c0fb92fb01f297bc8f09000601ac0191cbed22ccbfb911befdb50b000d01ac0195a1fb56d1e72a84fd199ccb0c000601ac0103cd9d03000a01ac010dfd02001a01ac01db01010000010700810fcd02000e892ba70986099fc5a9dcbb06e3f78dc3e7038ac1e39ee901ecdad592bf7bfeddaea138adfbf28f21e8b0de890ba2e5ca830acbf5edad44000601a801c3fccf8f01f3e7b3d309000601a801c8d4b922ea99d511cdffe10b000d01a80196a28f56d1e72aa98909001701a8018901001a01a801cc01000503f701c102000e932bb1098609a68ebebf9906e8dffad0bd038cda94eab301ee82f2f3857cd6ecf99b38d682fcf52280b4fe930baae6ffb10ad3b9c3df079da3d38103c6bdebf501f594d7a1018497b0b740f6c6a32382fa9711dac1db5a000d01a901978cf556d1e72ac79309001702cf019301001a01a901c001000603f5019f2bbd098609adfff182bd06eec49792f1038faad0abbf01efcce3b3d97dc0ccb9c739868bbd89229da0be9f0bb4b5bfb50adcbdf89b09d1f789f903c9bfa889039ba7d8d301c488eccd7096bb8b4e001a01a6018d8956d1e72aeb9f08001501a6011f0e9f03001a01a601b101000503ea01a902000ea72bc5098606f2b1d4e9e903918af881c701f0d3aeb4917e878c8f8f39a69192c122b0bdbea70bbae9ea8d0ae2c0f0c309d7ac98b103cbc0a5c1039d8eddbb01c4f6fde570d5bcb34c001901a60198e2c156d1e72b83a709001701a601a701001a01a601a8010200000f9702000eb72bd5098606fa8cd097d90394cbc7add701f2e0c4b5817f948bba9f39e69cbdb122d6f7beb70bc7d2bfbd0aeec6e19309e296b5a103cfc2a0b103a0dce78b01c6d3a09571d3bf83520019019e019a8db156d1e72bb3b7090015019e011e0eb703001a019e019601000507b7010ec52be309860397d48ce4a501f4cc87d5e301808fbaeffd3a9ea6b2f322f8ca9ec50bd2ee8a970af98bf3d909ebd3aec303d383fbf303a3f18fc101c893fe9f72c1e1a944001a01a101a2f356d1e72bddc508001701a101c501001a01a10187010100000f8102000ecb2be909860398fcaac4eb01f5b0fff68d0180c4aad0933ab6aad2fd2386fffecb0bd7d5aa990afdce8df709efdb99ad03d4c4d9fd03a59eb38f01c8e6cb9172f182a74d001901a1019be2fd56d1e72befcb09001701a101cb01001901a1010f8002000501a101fd02000ecf2bed09860399ecbeafef01f5f4a5b6a90180e7cabaf73ac6adbdd92390cebecf0bdaefbfc50b80cfca8b09f2b5e0c903d5c598d903a691f5c301c99dd3dd7390c2fb47001a01a1018dd956d1e72bfbcf08001701a101cf01001a01a101fc01000501a101fb02000ed12bef0986039aa4c8a5b101f695f896b70180f99ab0a93aceaef3872395b5ded10bdcbcca9b0b8290a89509f3e3849703d685b88703a6cbd6dd01c9b9988373a0a3a547001a019b01a38756d1e72c81d1080015019b011d0ed103001a019b01fa010005019b01f702000ed52bf3098601f6d99dd6d301819cba9b8d3adeb1dde3239f849ed50bdfd6dfc70b8591e4a909f6bdcbb303d785f6e303a7bf999101c9f0a0cf73bfe3f941001a019b01cde356d1e72c8dd5080017019b01d501001a019b01f6010200000ef502000ed72bf5098601f6faf0b6e10181ae8a90bf3ae6b3939123a3ebbed70be1a3ea9d0b86d2c2b309f7eaef8103d7c6969103a7f8faab01ca8be4f573cfc4a33dd7daef1c84fae110e9b08708e7fad90480dad702b3d081019ce39156d1e72c93d713a3810cb0a106b6ab02f5e501e0a375bd35b320851c0ed70ad709cd0983038101e701a5694d372321150f0b07050301130ef40102019e003f0101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1367,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block69 (.nil))
      30 2468 0xcd529f309861ec1f6e8dec712a7c7a59f9108a9a0b3eb9f068d97e1dfdb02e38ae6ceb501d586bdc8d36fccc4e98d32dcfcafe31eb7e49cd50a92cc89c709c4b3daa908c999fdb30396e6c8e302edddff9101dbb8b2d76ef9889b5c000501b801ef98c303000901b801dffcd503000601b8019fe356d1e7268bd516edb30b00080fe9019f01000601b801a92085210cd506001a01b801e301000502ed01d902000cdb29f909861ed0b1b084c912b09dd082df08ad998d8cf1069089f080f502e4b384aefb01d5ebb5e8fd7081b4c9a332f580cfed1ec699fcdb0a97b3a9c909c8f5f4c708cda1e89d0398a7a6ed02ef8ba2df01dca0aeb96fadd0b55e000504a501ffdb02000a0a9b01e29cdb03000501b50187dfed56d1e7269ddb16f89d0c00080fe001f101000601b501c72085210cdb06001a01b501d801000504a5010ce52a8309861ee8bdd1c3f712bed897a8e108b3e2a1efcf0694f2dd8dcb02e6cbb5fac501d793d3c9c370d9c4949d339d87dad31ede9e9ce50a9fb4def709d0b9caf908d4849aa3039ae8c3d302f1ac88e101ddcdd28770859e8b3dd7daef239b9fb363000901b801e5fce503000501b80188cad356d1e726bbe5178aa30c000701b801bfcf02000501b8013ff92085210ce507001a01b801c50101000011a102000cf92a9709861f98d694c2d312dbcda5f4e508c0f4cbb58b069ec4b7a6f702eafc9991d901d9e48f8acf7289e3aa9133ed95f09f1f8ea6dcf90aafb7c9d309dfc0f7dd08e1c8feaf039feafd9f02f5edd4e501e0a899a371b4b9b76400050a9201feaacf03001201b801a09f56d1e726f7f917aeaf0b000701b801c58b02000601b801dd2085210cf906001a01b801a001020000119702000cff2a9d09861fa790dbe8d512e4a3d0d8b308c4eda4d6dd06a1b6c5c89102eca4b6f29f01dac987aaf972bed38aa734859a90a91f9cdcbcff0ab49ee9d509e48391fb08e5d0e99903a1abdba902f79af8b301e190958571e981d164000501b5018e8af903001101b5018ae0a956d1e72789ff17b9990c000701b501c6dd02000501b50140fb2085210cff07001a01b501960100060a8c01832aa109861fb0e2b6828112ea87ed9ae708c7bde097e906a3ada4b3cd02ed94cadda301db8caceb9572e1f2f58b34959cfb851fa6aafd830ab7b8ff8109e784ce8f08e8abb0b503a2ac9a8502f88ebae701e1d5bcf1728c878d5a000501b50198cb9503001201b5018b8556d1e727968317c0b50b000701b501c7e902000601b5018f2085210d8306001a01b5018f01000601b501852aa309861fb5cba38ed712ecf9fbbc8108c8e5fdf8af06a4a8d3e9ab02edccd4d2e501dbadffcba372f3c2eabd349d9eb0b31fab929d850ab98689d709e8c5ac9908e9d8d48303a2ecb9b302f8c89c8101e1f890e7729dc9eb3dd7daef229deba362001101af018ba0b356d1e7279c8517c4830c000701af01c8af02000501af0141992085210d8507001901af01118b01010000000d9d2abb0986138fd3a6cab908d8c8e2fef706aff18cee9302f2edcbd4fd01dec1e0cccb74c781eb9534fdafb0db1fe4e99d9d0acca389df09face959108f9f7ffab03a8efb1db02fdfdaab901e597ffef73efead35c000501dd01deedd903001201dd01a0db56d1e727e49d17efab0b000701dd01b4bd02000b01dd019d01001a01dd01e30101000005030f031e2b370a0502020101020e0000001f02033c0c0c0804100816021603250008079001010700810000000da12abf09861395b7c38ced08db999ec08306b1e7ebd9cf02f3dddfc08101df85868ce774eaa1d5f9358db29bb71feeb7dda10acfbd9f8b09fdcfd1a508fcd2c6c703a9eff0b702fef0eced01e5dda7db7492f08f5c000501b201e8e18d03001201b201cbb756d1e727f0a117f6c70b000701b201b5c102000b01b201a101001a01b201dd01000508bc01db02000da32ac109861398a9d1ae8708dcc1bca0c906b2e39b8fad02f495e9b5c301dfa6d8ecf574fbf1cbab3595b3d0e51ff39efda30ad18aa9e109ff90afaf08fdffea9503aab08fe502ffaace8701e5fffbd174a4b2ed3dd7daef20eddae760001101b2018de0e556d1e727f6a317fa950c000701b201b68302000b01b201a301001a01b201da01000501b201cb02000dad2acb098613a6e498d48908e38ad183a706b7cc889c8302f6ae9b818d01e0cef6cdbb75d48196a535bdbadbcb208ba39dad0ad98bdf8f0a86d485e10984e29c9b03acf1accb0381cbb48901e7ad9f9f74fc80c33dd7daef2186bba910e9b08764000d01b2018ecbcb56d1e72894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201ca0102000010b902000db92ad7098613b890ee9ba508eafc83c6cb06bdb0a4deb702f8fed6c29901e298e78e8f76bde0d6d135edc39bdf20a88eddb90ae2da9f930a8fd8ba9d098cf1f1ef03aff2e8df0384a5fba501e8fd96e375e590f73dd9c5e921a495c510e9f0916a000e01af01cbdf56d1e728b8b918a1ef0b000701af01bbd902000b01af01b901001a01af01b801000602f701bb2ad9098613bb82fcbcbf08eca4a1a79106beabd4949502f9b6e0b7db01e2bab9ee9d76cfb0cc8335f5c4d18d20acf5fdbb0ae4a7a9e90a919998a7098e9f95bd03b0b3888d0384dfdcbf01e99fead975f6d3d53de2dccb21a98f9f10ecb0c360000d01c8018fe18d56d1e728bebb18a5bd0c000701c801bc9b02000b01c801bb01001a01c801b50101000006020e0119470127090c030603010e14000704930110a702000dc52ae3098613c9bdc3e2c108f2edb689ef06c394c1a0eb02fbcf9283a501e3e2d7cee377a7c096fd369dcbdbf320c4fa9dc50aeca8df970a98dceed9099581c7c303b2f4a4f3038780c2c101eacd8ea776cea1ab3e90ceb521c1efe110f8f2bd65000d01af0190cbf356d1e728dcc518b7c30c000701af01bee502000b01af01c501001a01af01a601000502dc010dcd2aeb098613d585fce7a908f88ead8c8706c781fef7e302fdafb9d9ad01e4e9a2cf9b77edffecc536bdd1b1ab20d8979dcd0af2dd89ef0a9edfe781099ab6d5fb03b4f5a2ab0388e7c7a901ebd7ddff7794aca33eb5a9bd21d5d6c91182f48561000e01ad01a1ab56d1e728f4cd18c5fb0b000701ad01c0ed02000901ad01200dcd03001a01ad019b01010000109302000dd32af1098613dddca7caf708fc8786add906c9f48d98fd02fed7d7b9f301e5ce9aefc578a2efccdb36d5d5d1b520e6ccfdd30af7c4a9f10aa3a2819f079da3d38103b6b680b501ecbfd9e177c8f4bd3ed0ede321e4c3d7118ab59b08e7fad90480dad702b3d0810191e1b556d1e72986d318d0e50cb0a106b6ab03c2b301e0a375bd35b320851f0dd30ad709cd0983038101e701a5694d372321150f0b07050301131092010201b000390101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1367,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block70 (.nil))
      31 2560 0x13b102000bfb299909861ce988bba4a911a5b8a3c8ff0cad83d0a1ed07ee8df8f2d105e1e88bedd502cfafa8a69b01c99cb1e3dd69b3b8c6c32ff4bccecd1cdfbdfbfb09cabfa9a90980d2d0e7088ca4bafd03809bc5cd02d9b6e8ff01e6c3dcfb61000601b8018afbb322f6ef8712ebdbeb09efa3f504fed98102d8c3fd7fdecd72ebff23fcfb208fd715cafd26000701b901a2d102000501b9013be72085230bfb07001a01b901b001020000000c8729a509861d85fdc9f0ad11b6e4f9909b07f5ffabb5f505e7cca8b08902d1ffe3e7a701cae6a2a4b16a9d9886ef30a4c58ee11cfca9bc8709d48de9ad0989d785a30894b490d103839d81e102dc91b09b01e8ab81875d000601c001d0a39f2399f4c312fecfb709f997a90583d9e502db9dd10180dee173df9b24a187208fd715e0d127000701c001a5f502000601c001a32085220c8706001a01c0019101000811ee01138302000c8d29ab09861d94b89196af11bfbba3f3e907f9f884d7c705eabeb6d1a302d3a881c7ed01cbcb9ac4db6ad287e78530bcc9aeeb1d8adf9c8d09d8f589af098e999fc10898bbfbbb0384dddfeb02ddbed3e901e99ed38d5b000501bc0145f2f79523abb7a11388899d09fe918305869a9702dccabb01819eeb6d99a724b38d208fd715ebbb28000701bc01a7c702000601bc01c12085220c8d06001901bc011382020005069701f902000c9129af09861d9e89ebafdb11c59fc0b69d07fcc8c098d305ecb595bcdf02d49895b2f101cc8ec084f76af5a7d1e930cccc99c71d94addc9109dc8f9edb09919adbd5089b96c2d70385de9ec702deb2969d01e9ebdf915a000601d0018a84b923b78eb5138eafe10a81b7bf0587efe302ddbdd70181c9c76dbdb324bf91208fd715f2d727000701d001a8d302000601d001d52085220c9106001a01d001f8010200001f0504121a0c1b04053004150c120008038b01eb02000c9729b509861dacc4b2d5dd11cdf5eb99eb0880c199baa505efa7a3ddf902d5c0b393b701ccf3b8a5a16baa97b1ff30e4d0b9d11da2e3bc9709e0f6bedd0995dcf5f3089f9eadc103879efcd102dfdfb9eb01eadfb1975a000601bd01acd8af23c8d1931397e9c70a86b199058ab09502deeac1018289d16df3c524d197208fd715fdc127000701bd01aaa502000501bd013cf32085220c9707001a01bd01ea01000a04c7019f29bd09861dbfe7e788b511d9bea49ed30885e290bcbd05f394e1b4f102d7a0dae9bf01cdfa83a5d96bf0d787c73184d68f891db680bc9f09e7aae9b5099bdfee9b08a4d3bbf903899ffa8902e1c6bed301ebf9c99f56000601ce01daf2f723dfffbb13a4b6cf0a8cfe91058ddbad02e0d0f90182df896ebbdd24e99f208fd7168bf927000701ce01acbd02000601ce019b2085220c9f06001a01ce01d7010100002201112e03161f010d060a1000070d910112cf02000ca329c109861dc9b9c1a1e111dfa2c0e1870888b2cbfdc905f58bc0a0ad02d890eed4c301cebda8e5f56c93f6f2ab3194d8f9e51dbfcefca309eac4fee1099ee1aaaf08a7ae8395038aa0b8e502e2ba818701ecc6d5a35b000501bc0146f2809b23ebd6cf13aadd930a90a4cd058fb0f902e1c495018389e56edfe924f5a3208fd716939528000701bc01adc902000601bc01af2085220ca306001a01bc01ce01000504b501bd02000cab29c909861ddcdcf5d4b911eaeaf9e5ef088dd3c2ffe105f8f8fdf7a502d9f196aacb01cfc3f3e6ad6cdab6c7f331b4decf9d1dd2ebfcab09f0f9a9b909a4e4a2d708ace391cd038ca1b69d02e4a185ef01ede0edab5a000601bd01a09ae3248384f713b7aa9b0a96f1c50592dc9102e3aacd0183df9d6fa881258dab208fd716a1cd27000701bd01afe102000601bd01d72085220cab06001a01bd01bc01000a07a301af29cd09861de6aecfede511f0cf96a8a30890a3fec0ed05faefdce2e102dae1aa95cf01d08799a6c96cfdd6b2d731c4e1b9f91ddcbabcaf09f493bee509a7e5deeb08afbdd8e9038da1f4f902e594c8a301eeadf9af56000501bc0147b7a887248edc8b13bdd0df0a9a98810594b1dd02e49de9018489f96fcc8d2599af208fd716a8e928000701bc01b0ed02000501bc013deb2085220caf07001a01bc01b301010000129502000cbd29db09861e888ccbc6bf1284edfa90d90899bdcee4d70681cfa8daf302dde9efcc9d01d1f2dcc7ab6df985e8b531fcebafbb1dfe8d9cbd09ffaf89bf09b2aaf1b108b8fad28b0390e3d0bb02e8a8f0d901f0bbe3bd60000601bc018896c524b7cd9113d3d7cd0aa5ded30f000501bc01e7b18b01859fbb70cab725c3bd208fd716c28b13000701bc01b4d702000601bc01b12085220cbd06001a01bc019401000501bc018d02000cc129df09861e91dea5dfeb128ad296d38d089c8e8aa5e30683c687c6af02deda83b7a101d2b68287c76e9ca5d399328cee9a971e87dbdcc10a82c99eeb09b5acadc508bbd599a70391e48f9702e99cb38d01f188efc15a000601b7019fa3e924c3a4a513d9fe910aa9858f0f000501b701e8a4a70185ca9770eec325cfc1208fd716c9a713000701b701b5e302000601b701c52085220cc106001a01b7018c01020000128102000cc729e509861ea098ed85ed1293a8c1b6db08a086e3c7b50686b895e7c902e082a197e701d39afaa7f16ed195b3af32a4f2baa11e9691bcc70a87b0beed09b9eec7e34c000701b701a4eda101f1fcc1c708000601b701c1f7df24d4e78313e3b7f70aadfee90f000501b701e9d19101868aa171a4d525e1c7208fd716d49113000801b701b501000601b701e32085210cc706001901b70112800102000011fd02000cc929e709861ea581da92c312969acfd7f508a1af81a7fb0687b3c59da702e0baab8da901d3bccd87ff6ee2e5a8e132acf3efcf1e9af8dcc90a88fdc9c309bbafa5ed4d000601b80193e58ccf01f2a387c909000601b801cdbeb124dad2cd13e6cb990aafd2870f000601b8018adf01869fcf71b6db25e7c9208fd716d7df12000701b801b7fb02000501b8013eed2085210cc907001a01b801fc010203000801b801cd29eb09861eaed3b4abef129bfeec9aa908a3ffbce9870689aaa488e302e1aabef8ad01d3fff2c89b6f868593c532bcf6daab1ea4c79ccd0a8c97deef09beb0e281079da3d3810394e5cbab01f2f093cd018497b0b748e4cbd524e6a9e113ecf1dd0ab2f8c305cde5ad02eafdfb0186caab71dae725f3cd208fd716defb7e000701b901b98702000601b901812085210ccd06001a01b901f30101000001070081000cd329f109861ebd8dfbd1f112a4d596fdf708a7f8968ad9068c9cb2a9fd02e2d2dcd8f301d4e4eae8c56fbaf4f3db32d4fafab51eb2fcfcd30a90fefef109c2f2fc9f08c7ecd9e50396a6a9b502eda49df701db95dee16ee7c5bd3dd7daef22e9d7d510e9b08708e7fad904df9cd302b3d08101878ab556d1e72685d316e9e50cb0a106b6ab03bad901e0a375bd3f9f2085210cd30ad709cd0983038101e701a5694d372321150f0b070503011311e7010101bc003b0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1367,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block71 (.nil))
      28 2374 0x604ea01a728c509861b9ed4d5908d10abffccd6bb0bd6a4a4bde107b6f4979bd505b9aac49ce903f28c8c94cb02bcfc87dec701be979e9f9163cf9c848f2da4818dc11b95cdbba7098799e98d08c1b3e1c307d3b6e3b102eb91a0c102c6bcf6bb01d9f0e0a762000601c401a5e4bf2181c8e311e7b2d709a9fc8904dbd3c502c5d0b178ddc166c5ab2280a7208fd714b3b109a2ff05e3a9038bd52f000601c401c31ce7240ba706001a01c401b101000606c401ab28c909861ba8a6afa9b910b1e3e998ef0bdab581ffbd07b9c4d2dce105bba1a388a503f3bcabaabf02bdec9bc9cb01bedac3dfad63f2bbeef32db483f89d1b9f9bfbab098ab3feb908c4b59dd707d691aacd02ec91df9d02c7b0b8ef01dabdecab62000601de01bcf1e3218d9ff711edd99b09ada2c504dda99102c6c3cd79889d66c5ab228cab208fd714bacd09a6a305e3a9038ce12f000601de01d71ce7240bab06001a01de01a3010100000718018e25030a0c0c0606020b12000a06cf01159d02000bad28cb09861bad8f9cb68f10b4d5f7ba890bdcbdb0e0ab07baecf0bda705bc9cd2be8303f494baf5b902bea4a5bf8d01befc96bfbb64848be4a52dbc85adcb1ba4839bad098c81898f08c5f5fbe107d7bece9b02ecd1fecb02c7ea9a8901dae4b2ad67000601c801c8b8b521938bc111f0ecbd09aef5e304de93f702c6fd9b799dcb66c5ab2292ad208fd714be9b09a7f505e3a9038da72f000601c801e11ce7240bad06001a01c8019c010203000701dc010bb328d109861bbbc9e3dc9110bdaca29dd70be2d6bd82f507bee5c9def905bf8ee0df9d03f69ce9d6a702bfccc39fd301bfe18edfe564b8fbc4bb2dd489cdd51bb2b8fbb30990e8a99108cab895ff07dbc6b98502ee92dcd502c997bdd701dbd884b363000501da0141eb8cab21a4ce9f11faa6a309b3efbd04e0d4a902c8aa8579ddd56db8d722a4b3208fd714c98527000701da018ef901c9d169cf38ff1ce7240bb30e001901da011587020005039801052d030b07060c2405130e0a0c00070cb7010107008104000603a401bf28dd09861bd8bef2a89510ced8f7e4f30bef88d5c88907c6d6fca29d05c4f2fda1d102c29cfee0df01c1aaffa0b965a2db84e72e84928de91bcfa4bbbf099ab6e99508d3bccabb07e3d68ed902f19498e902cbf284f301ddbfa8bf5c000601be01b0b49721c7d3db128d99ef09bde2f104e5d58d02cb83d97adde96eabf322c8bf208fd714ded926000701be01929d02000601be01bb1ce7230bbf06001a01be01df01000603a401c928e709861bf0cb93e7c310dd93bf8af50bf9b2bfacaf07cda09184fb05c9dbeaaea702c4b5b0aca901c2d39d80ff65faeacfe12eac9998cf1be7a8dbc909a2b89ec308db80a0ed07eab8c0df02f3d5b5cf02ce92eaf501df8086c95c000601e601ea95b121e4edcd129cfa9909c6838704e9eb8b02cda3df7bc8cf6f8bf522e6c9208fd714f0df26000701e60194fb02000601e601ed1ce7230bc906001a01e601bf01010000051e0c02170148130a06020605120005099f010b010408101e0c660b0d17320c0d000b098f01cb28e909861bf5b480f49910e085cdac8f0bfbbaee8d9d07cec8aee5c105cad799e48502c4edbaa1eb01c2f4efe18d668cbac5932eb49acdfd1bec8ffbcb09a485a99908dcc0fef707ebe5e4ad02f495d4fd02cecccc8f01dfa6cccb5c000501be0142f5dc8321ead99712a08dbb09c7d6a504ead5f102cdddad7bddfd6f9f8f22eccb208fd714f4ad27000701be0195c102000501be0139f71ce7230bcb07001a01be01b901000601be01cf28ed09861bff85db8dc510e5e9e9eec30bffcbcbcef907d198eaa6cd05cccdf8cfc102c5ddce8cef01c3b895a1a966afdaaff72ec49db8d91bf5debbcf09a79fbec508dfc2bb8b07eec0abc902f59693d902cfc08ec301dff3d8cf5c000601be018ce9a721f6b0ab12a6b3ff09cafce104ecabbd02ced0c97c88d96fc5c322f8cf208fd714fbc926000701be0196cd02000601be018b1ce7230bcf06001a01be01ad01000601be01d128ef09861c83eec89a9b10e8dbf88fdd0c81d3faafe707d2c188879305cdc9a8859f02c695d882b101c3d9e881b766c1aaa5a92ecc9eee871bfac5dbd109a8ecc99b08e183999507efedcf9702f5d6b38702cff9efdd01e09a9ed15c000601be0198aff921fc9bf512a9c7a109cccfff04ed96a302cf8a977c9e876fd8dd22fed1208fd714ff9726000701be01979302000601be01951ce7230bd106001a01be01a701000601be01d528f309861c8dc0a2b3c710eec094d2910c85e4d7f1c307d591c3c89f05cfc086f0db02c785ebedb501c49d8dc1d366e4ca908d2edca1d8e31c84949bd509ac86dec708e484d5a907f2c896b302f6d6f1e302d0edb29101e0e7aad55c000601be01afbd9d2287f38912afede509cff6bb04eeebef02cffdb37cc8e36fff91238ad5208fd71586b326000701be01989f02000601be01a91ce7230bd506001a01be019b01000504d5010bdb28f909861c9bfae9d9c910f796bfb5df0c8bfde4948d07d98a9ce9f105d2b29591f502c8ae89cdfb01c58285e1fd6799b9f0a32ef4a5f8ed1c92c9fbdb09b0edfec908e8c6efc707f6d0819d02f897cfed02d29ad5df01e1dafcdb5d000501c10143d291932299b5e712b9a7cb09d4f09504f1aca102d1aa9d7d88ed70b8df239cdb208fd715919d27000701c10199f102000501c1013ac71ce7230bdb07001901c10114890101000013e702000be7298509861cb8eff8a5cd1188c394fcfb0c98affcd9a107e0fbcfad9505d896b1d4a902cafec58f8701c6cbf6a2d1688399b0cf2fa4aeb9811cafb5bbe709babcbecd08f1cba48307fedfd6f102fb998c8102d4f59cfb01e3c2a0e767000601d60197b8ff22bcbba312cc9b9709dee3c904f6ad8502d483f17e898171abfb23c0e7208fd715a6f126000701d6019d9502000601d601831ce7230be706001a01d601e601020000650c1f180c0c0a0c020f092c04010e14000a01c5010bf3299109861cd5e586f1d11199efeac4970ca4e2959eb507e8ed81f0b905ddface96dd02cdcf80d09301c895e6e3a568ecf8f0fb2fd4b6f9951ccca0fbf309c48afed108facfd8bf0886efacc502fe9ac89502d7cfe49701e5a9c4f3018497b0b744dce0eb22dfc0df12df8ee309e8d6fd04fbade902d6ddc57f8995729f9723e4f3208fd715bcc50cb0a106b6ab03a0b901e0a375bd3bbf2085230bf30ad709cd0983038101e701a5694d372321150f0b070503011313c5010101bb002f0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1367,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 164 0x109502000506018d0201000010850700051b01ed02060b1f241c2017050f060a050feb1000053b01e50100050601df0100053501dd020f05050a26044004170412040c050200000fcf021a060417010a0e2d1f0d07130301010110050fcd020300000fc33000050601b30100050601ab010005060199010005060189020100000f830700050601ff0100050601fd0100050601f9020100000ef702010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1367,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block73 (.nil))
      35 191 0x12830200050601ff0100053c01f702031c0c0c2108020511120d060c050101100511f51600051b01eb0208070612181860110502140c17050c01100511e90203000011e71c00050601db0100050601c70100050601a301000506019901000506019102010000118f0700050601e70100051c01df0212140e30181608110704030701040e0502000010dd1700050601cd0100050601bb0100050601b70201000010a902075b16140f010316080510a702030000109d02011c00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1367,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block74 (.nil))
      36 223 0x14bd02040a0f3211340f01030502020c0502000014b11600050601ab01000506019f02010000148d0700050601eb0100052101c9020b090406060c18184503021003020101100513c70203000013b31c00050601950201000013850700050601fd0100055101ed020b042306041810170130021401020e0512eb1400051901db02131f150912061002141c120303010e0512d91400051901d1020b030917144e18020703050402020e0512cf1400051d01bf0100051d01b7021610200e15081507031812070c0512b502030000129702010000128f02012000450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1367,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block72 (.nil))
      21 2140 0x2216023213020309012d050209020e0008128d0117e9020004000601d90119ecad90bb9f0fc181bd89f90b89eee2bdfb0786a3caa7b718000601c10103d8cfcbbfa906000601bb01029bc9ada5ff06000601b5010180f2e685d106000501af013c93b893d905006501aa01270add03001a039a01e8010bfb024dc587b1b1dd0add27fb09860595d5e9d8d302ace198e2bd01b4baa8bb8b5ec38f8cd52afbccd79b19e3e19add08cbf5de9f0889d8c8d107a1abbdeb02d8c8989b02b5e3e9f901cedec1dd5dfcb5933dfaaee51fa9bcb110f2e9ed08ecf4b304bce48702b4fceb72c79b66fef920a1dd208fd713adeb08e6a505e3a902f7b70184000601f001d11ce71f0add06001a039a01f4010400001302011503020a0d1719141d0212010102011218000a03aa010601d90119ffd0c4edf70fccc9f68ee10b92909dc1b3078bc4c1a9cf18000601c10103dbb089eb9106000601bb01029d9ceca6d706000601b5010181d2f785f906000501af013cc0a6bec105006501aa012701001b01aa0117c1010be7024dfef1cec9e50ae5288309860599c3a7afcb02aec1c0b8c501b5c0f3bbc35f89cee29d2b9bd2acd319f6fe9ae508d2aa88f7088fdbc0f907a6e0cca302dac995d302b7caeee101cff8d9e55ec2c08b3ea8c9ad1fc0ead910ffb6f508f3c1ab04c08f9f02b6e3a3739cd367cbe120b9e5208fd713bca308eced05e3a902f9cf0185000502800135f91ce71f0ae507001a03a401e00103000003282017020117011510010501050e00000001010d3b63150102141b0d03040203011028000a0bc8010601d9011aab809adffd0fe6ccf6b9cb0ba4dbc2a9910797aecd8ec505a299d2939903e1c9968ddb24000601b50102a0f8da889d06000601af010183ab9da6d306000501a9013da59edeeb05006501a401270af703001a039501ef010bbf024f8180d09ff70af72895098602b2ba99da9701b7efdc9cc160a89e82df2be3df8cf11aa29fbaf708e0dfe8fd089da28fd307b2f88ce102df8baff102bbd2d9cb01d2d3cff75fe098d93f90c58f1ff5b2f3119be4a70982aeb904c7d0b502bae9e174dcf168f8cb20eff7208fd713dce108fbcf05e3a902fec57e000501f10136d31ce71e0af707001a038f01b7010300001f0201022407052904031824070101041016000908b60116c5020004000601d9011ac38cbc9fab0ff587bddfcd0baf85ac8db7079df7e1f1a305a782bf9fef03e581e484bd02b4d2cba5e102a38188e98b30000601a9010184a3b2c78506000501a3013ddda8d4ad050065019e01270b8103001a02f301c4010ba7024fc9a5b4de810b81289f098601b997f9fd876180adcdd92c8be697d71abaa3db8108e8e19eab08a4e5e68507b9dabee702e1ccccd702bdf3bfcd01d494ae8160b7e6af3fcaa6a92092cce511abc4d1098acecf04cbe6b302bd89e775c7d769d8cd218e81208fd713eee70983e905e3a90381a378000601d501851ce71d0b8106001901d5010ba201040000000b8f28ad09861ae4eab7f8851089a6a1c8830bbdbff3b3b907a791b2958d05ade28b988103e9ead1919302b7db90dcaf02a5f3978aa501bb83bd9de90185cbd0a7cb61fbdd83b73eabe9dfa32cc3f08d991adbf6bb8f08f3fce98508afaaf8cb07c397b88902e58ea89902c187e88301d6a2988f7b000601d3019b94e720bbbdeb11c1cbbf099695a104d1d1fd02c09d8976dd996adf8321b88f208fd7148889098fa705e3a903858d2f000601d301cb1ce7270b8f06001901d301168b0101000015fd02000b9328b109861aeebc9291b1108f8abe8ab70bc1d0d0f59507a9e1edd69905afd8ea83bd03eb9af0a78702b8cba4c7b302a6dcf6cad101bbc6e2de850185fbd8e7df629efcee9b2cd3f2f7f51ae5c4fb9308f796feb108b2acb4df07c5f1ffa502e68ee6f502c1fbaab701d6efa49379000601d301b2a28b20c794ff11c7f2830999bbdd04d3a7c902c190a57787f56b85b721c493208fd7148fa50992cb29000501d3019901000601d301df1ce7260b9306001a01d301fc0102000015f502000b9528b309861af3a4ff9e871091fcccabd10bc3d8ffd68307ab8a8bb6df05b0d499b99b03ebf2fff28102b983aebcf502a791e6aae701bbe8b5be93018693dd87e962b0cce3cd2cdbf4ada31aeaac9b9508f8e4898708b3ed92e907c79fa2f302e6cf86a302c2b58bd101d795ea95780006029001bde8dd20cd80c911cb85a5099b8efb04d492af02c1c9f3779da366c5ab21ca95208fd71492f309949d05e3a90386df2f0006029001e91ce7260b9506001a029001f401020000040401190e08021602542004152701010a0112000000031201020f0e1101400801180c02010a102c000716011f040118182605051601011507150e0f000a03b0010b9928b709861afcf6d9b7b31097e0e8ee850bc7e9dd97df07addac6f7eb05b2caf8a4d703eda39f87f502b9f3c2a7f902a7fbc5eb9301bcabdafeaf62d3ecceb12cebf797ff1af3fadb9908fbfe9eb308b6eecefd07c9f9ea8f02e7cfc4ff02c3a8ce8501d7e2f69969000601df01d4f68120d8d7dd11d1abe9099eb5b704d5e7fb02c2bd8f77c7ff66c5ab21d699208fd7149a8f0997c105e3a90387eb2f000501df0137fd1ce7250b9907001a01df01e5010100000a0b1b0e3a2a0d0a07010a10000701d20115cf02000b9f28bd09861b8bb1a0ddb510a0b793d1d30bce82e9baa907b1d3a099bd05b5bd86c5f103efabcde8e302bb9be088bf02a99a958bd501bd90d39ed96388dcaec72d83fbb8891b82b0bb9f0980e5beb508bbb0e99b07ce81d4f902e990a38902c4d5f1d301d8d6c89f018497b0b740f7c9f720ea9abb11dae5cf09a3af9104d8a8ad02c3e9f978888966c5ab21e89f208fd714a4f9099cb705e3a90389bd01c9d169cf389b1ce7250b9f0ad709cd0983038101e701a5694d372321150f0b070503011315ce010201cb00230101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1367,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 166 0x109502000506018d0201000010850700051f01ed0217010413010d0402290c030110050e050feb1400053901e50100050601e10100053301dd022506122b02270a0204050f010c050200000fcf0203061e190b0112100101400701010e050fcd020300000fc32e00050601b50100050601ab010005060199010005060189020100000f830700050601ff0100050601fd0100050601f9020100000ef702010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1367,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block77 (.nil))
      35 216 0x12830200050601ff0100053c01f70207110f09170c24191406040c03040e0511f51400051d01eb02020d01180b0c100917011e11010212020102120511e90203000011e71e00050601db0100050601c90100050601a301000506019901000506019302010000118f0700050601e70100053101e1021502070101121e18042c2e0101010e0510df020301020406193c050d08521455070801100504000010dd2c00050601cd0100050601bb0100050601b90201000010a9021902190d051619030a330f010c0510a702030000109f02012000430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1367,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block78 (.nil))
      36 271 0x14bf0212043204141107120501181701010e0514bd020f0e0d1a0b1702180a0d011802070f01100504000014b12d00050601ab01000506019f02010000148d0700050601eb0100051d01c90216021808100d0516200303130c0513c70203000013b5180005060195020100001387021505060c10244f010a05020403010e0513851a00052501fd0100055901ef0212061811070c0c0e02010601042c090706010101140512eb1a00051701db02070d010a10304109020f07010c0512d91200051d01d3020c0c12020f0d0d0b1701390a0e0005010101120512cf0500051f01bf0100051f01b7021207070e210118150201250b13060e0512b502030000129902010000129102012200450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block76 (.cons rankEight1155Head1229component_07Block75 (.nil)))
      31 264 0x17ed02130402150110091801110402011815080d050101140517e90203000017c70202030202060f030c01844a070905020e0517c33500052f01f50202050219180215492606020211072d04100502000016c9020b3716021610090c0612010d0c0516c70203000016910201000016813600050601f90100054601e90216022f01290117071205030510020e0515e7020e22090f220706010c2a050204080e0504000015d30204020455040e0c25010901020c0515cf3b00052301b50100050601a70201000015a1020e04061807171019161a01190c05159f02030000158b0201000014e30222182607031806050c01020610010e0514e10203000014c302013f003b0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block80 (.cons rankEight1155Head1229component_07Block79 (.nil)))
      31 322 0x17ef02710105160d0e181008061208190e0101100517e90203000017c70213210e0314011b0601390e020c0517c32e00053501f5026d0108120107182e0101181802070c020101120502000016cb020612071719080f010729021003020101100516c70203000016910201000016813c00050601f90100055f01eb02022404270e031b0312010a0515e7020b010c0e3015010101181304030707070101120504000015d302180105320711070a0403120618090f01100515cf3f00051501b702070f0c0b03291c0310390a0515b51000051f01a90201000015a1020508080916021415041b18020f080e05159f02030000158d0207101917012d03070e0310080a0806011005158b0203000014e5021208060e0a1720110b0b021812040201100514e30212062f192c04180801100a0514e10205000014c5020167003b0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1361,1,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 1851 0xdf72b8f09861486ba8b9ebd098ec8f9bcb306d7be83dfbf0384edd3949101e9a898a5d77a9b92e98937c6c2dea721aaa885b10b8e8dacbb0ab8bd89f53e000601c601bdbf83a701f1afc0ad09000601c601d292e122bdd2ab11add6c90b000e01c6018ea756d1e729f2f71991e10b001401c601f701001a01c601ef0101000047070c06180c02120d0101011818180110160008049501eb02000dfb2b930986148c9b87f1e9099197f7f9c706d9b3d7fba30385dda7fded01e9eb97fedb7abe9eed8537d6bcc8eb21b3f1928d0b91a5dbaf0abbbcedc140000701ae01bef9eb01f1f4e89908000601ae01e4b5fd22c7c5df11b2d4c50b000e01ae01b8eb56d1e729fefb1998fd0b001401ae01fb01001a01ae01ea010005048f01e902000dfd2b950986148f8bc69bbf0992bfb7989106daaec2899503869592b2db01ea8cd7eb9d7acfe4ef8337deb9be8d21b8d5d8bb0b92f1f2e90abcfcdfa740000601a501befef58d01f297bc8f09000501a5013fedc7cb22ccbfb911b593c30c000d01a50194ce8d56d1e72a84fd199ccb0c0013048d010dfd02001a01a501e8010006078401892ba10986099aacb2cfcd06e08fbedcc10388e490efef01ebd5d6f6a97bb988faf7388ea6fdd921d5b0fecf0b9cbaffc50ac5fc8a8b36000601bc01c1fed8d901f3e7b3d309000601bc01a4b19f22ea99d511c48db70b000d01bc0195cdd956d1e72aa98909001701bc018901001a01bc01d9010005078201300219010101181d0e050a000902fa010fcd02000e932bab098609a0f1eee8bf06e4f5d1a1fb038afba4f89501ecfd9694f37c90e784ed38b697c88321eda7deb50ba4b7f4e70acdbbc38907999be89703c4bec18301f594d7a10183cd8ef140d289a52382fa9711d0c8ad5b000d01ac0196b88356d1e72ac79309001704a3019301001a01ac01cc01000506ea01bf02000e9f2bb7098609a8deea9ffb06ead6cdf5a7038dcaa3b5a901eec6959fff7cfa8b90e138e68587cf228a8384c90bae8181c30ad6baeded09d1f789f903c7bea4cf039ba7d8d301c39ad8eb7096bb8b52001901d10197b7cf56d1e72aeb9f09001701d1019f01001a01d101be0102000007010c0611311e092204150103010e000000013c061208101812060612010c24000a0bb3010ea72bbf098609adfce79aa306eec1f6acef038fa9cd88e101efcc94d2877dc0a398d93985f8dcd7229d959e810bb4b1dfab0adcbab58509d7ac98b103c9be91d7039d8eddbb01c488ac9370d5bcb34f001901a601988cd756d1e72b83a709001501a6011f0ea703001a01a601b5010100000fa302000eb72bcf098606f698c79bff0392e8a0afd101f1d893b6977eccd3a8c939c5e086e722c3b9d0f10bc1939afb0ae8b9c3b509e296b5a103cdbdebe703a0dce78b01c5e3d2e371d3bf8352001901a30199b6e756d1e72bb3b709001701a301b701001a01a301a201000607cb01c52bdd098606fcf4adfd9d0395ef89a1d301f3c2d2ade57fc7bdb6bb39fdcabbd522e4f9bdb30bcca8bf910af2f8dfff09ebd3aec303d0fdcad503a3f18fc101c7a3c4c972c1e1a948001901a4019acbd556d1e72bddc509001501a4011e0ec503001a01a4019301010000010700810f8d02000ecb2be30986039796c8c09d01f4a791f3ab7ffc8fbcb53a95c19bbb22f3a790bd0bd18d85bf0af7b8b5b109efdb99ad03d2bdbcbb03a59eb38f01c7f5e38772f182a750001a01a1018bbb56d1e72befcb08001701a101cb01001a01a1018c01000501a1018902000ecf2be709860398869da9f901f4ea91ccaf01809f9bc0b13aa5bb85ff22fcf09d990bd4a5b4b30afab898fd09f2b5e0c903d3bdb2ff03a691f5c301c8acccdb7390c2fb47001a01a101b5ff56d1e72bfbcf08001701a101cf01001a01a1018801000501a1018702000ed12be909860398be87dee701f58bd1b8f10180b0e1c2af3aadb7fba12381d4e3c70bd5f1cbed0afbf88ae309f3e3849703d3fdaea103a6cbd6dd01c8c881c573a0a3a547001a01a101cba156d1e72c81d108001701a101d101001a01a1018601000501a1018302000ed52bed09860399addcc8c301f5ced191f50180d3edc6ab3abdb1e5e5238b9df0a30bd989fae10afef7eeaf09f6bdcbb303d4fda4e503a7bf999101c8feeb9973bfe3f947001901a1019bf5e556d1e72c8dd509001701a101d501001a01a10182010200000f8102000ed72bef09860399e5c6fdb101f5f090feb70180e5b3c8a93ac5aedb87239082b6d10bdad6929b0b80b7e09509f7eaef8103d5bda08703a7f8faab01c99aa08373cfc4a34d001a0192018b8756d1e72c93d70800150192011d0ed70300190192010f8001020000000ee12bf909860181bd91d29f3aed9fa5b123a7f996b70be2d387bd0b87f7999309fecda18703d7fd88b103aa99e0ad01caa3a895749ea5f53db586f91bf59ab710dff6a108e380ff03febad102b2a397019cf5b156d1e72cb1e11398970cb0a106b2dd02f49301dfa574fb35951ff31b0ee10ad109cd0983038101e701a5694d372321150f0b07050301130ef50101019600370101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1361,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block82 (.nil))
      23 1651 0xf030107100b0f04020c06154b0d000507d501080f19061211020401380b060c000c01d901a32abb0986138dc5d1c8a108d7ce99b88f06af979b988b02f2c4dde88501dea99ed88374ba9695dd34f7c4a1931fe1a8faa50acb8dd3b709f9c1deb908fdffea9503a8c0ca9302ffaace8701e5fffbd173e388cb3db586f920eddae75c001201d901919356d1e727f6a317fa950b000701d901b68302000b01d901a301001a01d901e9010100003f040b16142d01010118171004030201100000001018033f02030130080907010c26000b05ec01ad2ac50986139bf88998cf08de93d5d18106b3fdadddc502f4dbf1f0ab01dfd0ddf6cd7591f49fd3359fb4ebbd1ff99fda8b0ad38ac8d90a818197b70984e29c9b03ab80b2bd0381cbb48901e7ad9f9f74baa5853db586f92186bba910dff6a160000d01b2018dfbbd56d1e72894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201d901000502e101c702000db92ad1098613ad9aff92d308e680d188bd06b9deaab0f102f7aaf0adbf01e199dd81d975fb98abc735cfa2ab892095fb809f0adcd3d5b50a8a80c29b098cf1f1ef03ae8096890384a5fba501e8fd96e375a2fab13db6f0ef21a495c510e0b68764000d01af018efb8956d1e728b8b918a1ef0c000701af01bbd902000b01af01b901001a01af01c601020000000dbb2ad3098613b08bbdbca908e7a890a78706bad994bee302f7e2dae2ad01e1bb9cee9b768cdeadc535d79fa0ab209adfc6cd0ade9fecef0a8bc0b481098e9f95bd03aec091ab0384dfdcbf01e99fead975b4b3a33dc082bd21a98f9f10e2f58567000e01b20190ab56d1e728bebb18a5bd0b000701b201bc9b02000b01b201bb01001a01b201c30101000010b502000dc52add098613bebdf58cd708ededccbff906bfbfa7849d02f9f9eeead301e2e2dc8ce576e4bcb7bb35ff8fead520b2d6a6b30ae69ce2910a92ffecff099581c7c303b0fff9d5038780c2c101eacd8ea7768bcfdd3deddac321c1efe110efaffb6a000d01d9018ffad556d1e728dcc518b7c30c000701d901bee502000b01d901c501001a01d901b4010200000a070302010131062927071911000604d701100c0101181610211917011602010e000c04c501cd2ae5098613c9ffeeb3af08f38bc9baa106c3aacfbbe502fbd998be8b01e3e8dbbeed77aad4bfb3369f83bfdd20c5e8bfeb0aeccdbff90a98ffb497099ab6d5fb03b2ffe6dd0388e7c7a901ebd7ddff76d1b3a53e92a0fb21d5d6c910f9abf360000d01c10190cfdd56d1e728f4cd18c5fb0c000701c101c0ed02000901c101200dcd03001a01c101a90101000006121146040323190b0101020c12000703800110a102000dd32aeb098613d2d1a9b0b108f7828795ff06c69b8de5bb02fd80d7dcd501e4cd9b84b377dfa6c5ad36b6fa9fc320d49692f50af1b286a70a9dbf89c941000601ad01b4bfd8c301ecbfd9e17785ddfb3eadd5e521e4c3d71180e8ed19000e01ad018fc356d1e72986d318d0e50b000701ad01c2b302000b01ad01d301001a01ad01a001020000109902000dd92af1098613dba2e4adb308faf8c4f1dd06c98bcc8f9102fea896fb9f01e5b1dac9f97893f8cba736cef0ffa920e2c3e5ff0af696ccd50aa1fedefb46000601d201b5ffcaa901eda7d5c377ba88d13ec98acf21f3b0e51188a5e719000d01d30191cfa956d1e72998d918dbcf0c000701d301c3f902000b01d301d901001a01d3019801020000032c2e03022c0c05080103010c0000006f0301020101191305020e06010223000c01d501df2af7098613e3f49faab508feef82cdbb06cbfc8ab8e702ffcfd699e901e6969a8fbf78c8cad1a136e6e7df8f20f0f1b9890afafb93830aa6beb4ad3c000601d501b7bfbc8f01ee8fd1a509000501d5013ee4bfb922829df3118fe2e10c000d01d501928f8f56d1e729aadf18e6b90c000701d501c5bf02000b01d501df01001901d501108f010100001805011131060f340503011103010e0000000c05032b210118181404060607060e27000a01b2010df12b89098613fde8d0a1bb098ad2bbe0d506d4cdc5b5e90383c693f5c701e8c3d8e09179e6c0e38f37aecbfec1219bfab2a70b89a8e68d0ab3fdb4c307999be89703bbff91c101f0c7c4cb0183cd8ef13fb6ddf722aee59d11a699cf08e380ff03febad102b2a3970193cec156d1e729e0f11986f70cb0a106b2dd03ca9101dfa574fb35951ff31f0df10ad109cd0983038101e701a5694d372321150f0b07050301130ff7010101a800250101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1361,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block83 (.nil))
      20 1724 0x1008070124144316031104040c0d000801ce01f902000cd329eb09861eabfea29ea7129ab294c5b108a3a2b7f0ff0688e686ecbb02e18bbda5d501d3eda4e3b36efca5c6ad32b8bfcec31ea1f2fbf50a8ba6a9a709bdc696c908c7ecd9e50394c287c302eda49df701db95dee16ea9a4fb5e000501ce01d68fa303000a01ce019cd302000601ce01bec356d1e72685d316e9e50b000701ce01bad902000601ce019f1ff3210cd306001a01ce01f801020000640f03010534100c092f041711000b01ce01f502000cd529ed09861eb0e4b4e3e1129da2d2ef8708a4c9f78fc90689e0f0faad02e1c3a7dac301d48ee4cff56f8debc8ab32c0bcc3e51ea6d7c2a30a8cf2c0e109bf8688af08c999fdb303958282e502edddff9101dbb8b2d76ebadded5e000501ce01dbcd8503000901ce01dffcd503000501ce0186d3e556d1e7268bd516edb30c000701ce01bb9f02000601ce01a91ff3210cd506001a01ce01f401020000010d052f0108391a040d0a0101010e14000806a101e902000cdb29f309861ebf96ecb48f12a5f48dec8908a8c0b4eba7068cd1afa48302e2eae6f98d01d4f3a495bb6fc2bdcea532d8b3a3cb1eb58595ad0a91d7878f09c3c5dde108cda1e89d0396c1f4cb02ef8ba2df01dca0aeb96eef88c35e000504d101ec86ab03000901b601e29cdb03000601b60193cb56d1e7269ddb16f89d0b000701b601bcf102000601b601c71ff3210cdb06001a01b601e80100050aea010ce529fd09861ed795c98fb112b4a6c5bcb708af85f184990691b7c1e9bd02e581fb81b301d69ae3b485709a9bd89b3380a3edf51eccfbf5930a99d3fcb109cb8596df08d4849aa3039981dcf502f1ac88e101f5b49e930183cd8e5b000501b8012387bb03000904eb0104e5fce504000501b80187fdf556d1e726bbe5178aa30c000701b801bfcf02000501b8013ff91ff3210ce507001a01b801d50101000011b102000cf92a9109861f879382c5f512d18bb4dd9308bc90e9b5fd069b83e6f4b102e9b0a391ff01d8e9e1f19971c9d7ec8733d08582c91efce9b4df0aa9cde6f509da8488db08e1c8feaf039e81adc902f5edd4e501e0a899a370f4ddf13db586f921feaacf6c001101e30189d2c956d1e726f7f917aeaf0c000701e301c58b02000601e301dd1ff3210cf906001a01e301b0010200000f0130290403210c0102030b030402021000000068010a050e0424421404030925000f03af010cff2a9709861f95c5ba96a312d9dcefda9508c087a791db069df4a59e8702ead7e2b0c901d9cea1b6df71fea9f28133e7fbe2af1f8b9787e90aaeb2ada309dec3de8d08e5d0e999039fc19faf02f79af8b301e190958571a988c75b000501d0018e8af903001201d00192af56d1e72789ff17b9990b000701d001c6dd02000501d00140fb1ff3210cff07001a01d001a50101000019040124241104010128060304110314000901e001119f02000d832a9b09861f9f91dfa19712dfbdecadc108c2d6a5ceef069fe9f9b9eb02ebc7b79aa501da91a18fe372a1b5f5fd33f7f5ccf31f94e094c50ab1cadc9709e1c3c1d908e8abb0b503a0c195f302f88ebae701e1d5bcf171cbfaab5f000501df0198cb9503001201df01bcf356d1e727968317c0b50b000701df01c7e902000b01df018301001a01df019e010200000b0a031d120d2319061202170c000000051218340c070119090f0507090201011026000a04a6010d852a9d09861fa3f7f1e6d112e2aeaad79708c3fde4edb906a0e4e3c7dd02ebffa1cf9301dab2e0fca572b2fbf7fb33fff2c2951f99c4daf30ab396f3d109e383b3bf08e9d8d48303a181919502f8c89c8101e1f890e771ddb39d3db586f9229deba363001101b8018ad29556d1e7279c8517c4830c000701b801c8af02000b01b8018501001901b801119b0101000010f302000d9d2ab509861fddc1d0a8891384f496cb9f08d3d7dbdcb106aca6dceeb502f19d9ec9bb01ddc4df92bd7485c48fe334dfcdc1ad1fd2fba79b0ac6a98d8909f582898708f9f7ffab03a780d8ad02fdfdaab901e597ffef73aeddf565000501b201deedd903001201b201d1ad56d1e727e49d17efab0b000701b201b4bd02000901b201210d9d03001a01b201f20102000010ed02000da12ab90986138ad5939ecb08d6a6da99c506ae9cb18a9902f28cf3b39701de87deebc174a8d093df34efc7abf11fdcc4b3f70ac9c1bbfd09f881ecd308fcd2c6c703a880cef102fef0eced01e5dda7db73d1cfd93db586f920e8e18d10dff6a108e380ff03febad102b2a397018cfbf156d1e727f0a117f6c70cb0a106b2dd03b5c101dfa574fb35951ff3200da10ad109cd0983038101e701a5694d372321150f0b070503011310ec010201b500250101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1361,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block84 (.nil))
      30 2446 0x107008113c502000bfb299309861cd8eff2aeaf119bdcde9be90ca68bb181cb07e9d8d9afc705dec9ca89a302cdf2f38fed01c8ababbcdb68f89cef852fd9c7a6eb1ccfaae48d09c58ea1af08fbcb87c1088ca4bafd02fec3d7eb02d9b6e8ff01e5c29b8d65000601b8018afbb322e39fa112ebdbeb09efa3f504fbf29702d8c3fd7f96eb72ebff23fcfb1ffdd115cafd26000701b901a2d102000501b9013be71ff3230bfb07001a01b901c40100060ac40187299f09861cf5d4e1cf8b11acffd495ed07f1c5d4e78305e4aac6dccf02d0c1f1cd8101c9f4aac7e769e1c0faf93089b4e6b71cec868aa109ced7ae8b0984cab2a50894b490d10381c3bbb702dc91b09b01e7a8bda156000601b901d0a39f2386918512fecfb709f997a90580f09302db9dd1018096b76ce39524a1871ffdd115e0d127000701b901a5f502000601b901a31ff3220c8706001a01b901a501000601b9018d29a509861d8487999fb911b5d18f92ef07f5bc92c2e105e79b8586a502d1e9b0ebcb01cad8ea8dad6a969380f330a1abc69d1cfab3ddab09d3bbf4b909898a87d70898bbfbbb038383ad9d02ddbed3e901e89bceab56000501b90145f2f7952397c9f71388899d09fe91830583af9102dccabb0180d69d6d99a724b38d1ffdd115ebbb28000701b901a7c702000601b901c11ff3220c8d06001a01b9019501000601b9019129a909861d8dd3beaaad11bbb28be69b07f88b90fff505e990d9a28902d2d985d5a701cb9be9e6b16ab99f84ef30b1a5b0e11d83fcea8709d6d4a3ad098c89eba3089b96c2d7038483a3e102deb2969d01e8e8af8756000601b9018a84b923a39ac3138eafe10a81b7bf058583e502ddbdd7018180e16dbdb324bf911ffdd115f2d727000701b901a8d302000601b901d51ff3220c9106001901b901138b0200060aea019729af09861d9c85f5fadb11c483c6e39d07fc81cedbd305ec8197cbdf02d480c4f3f101cc80a9abf76aedf18ae930c99c90c71d92aabd9109dbb8e9db0990c9c0d5089f9eadc10385c395c702dfdfb9eb01e9dbc09156000601d001acd8af23b4d3b51397e9c70a86b1990587c2e302deeac10181c0c76df3c524d1971ffdd115fdc127000701d001aaa502000501d0013cf31ff3220c9707001a01d001fd01010000153507020116321805060a040c120008039001eb02000c9f29b709861daf9ec090c311cfc5c089f508819fcbd5fb05efecc083a702d5dfeec7a901cd86a8ddff6bb48992e130e98fe5cf1da5bcd6c909e1e9c7c30996c987ed08a4d3bbf90387c382cf02e1c6bed301eaf581c95a000601bc01daf2f723cbf4cd13a4b6cf0a8cfe91058aec8b02e0d0f9018295cf6ebbdd24e99f1ffdd1168bf927000701bc01acbd02000601bc019b1ff3220c9f06001a01bc01ea0102000012e102000ca329bb09861db8eae59bb711d5a6bcdda10883eeca938f05f1e2949f8b02d6cfc3b18501cdc9a8b7836bd79596dd30f989d0931daf85e3a509e581f6b70999c8ebb908a7ae83950388c2f99302e2ba818701ebc1e2a560000501d40146f2809b23d7c59913aadd930a90a4cd058cc0df02e1c4950182c0936edfe924f5a31ffdd116939528000701d401adc902000601d401af1ff3220ca306001a01d401e0010200000608020314040e090176260c181404011016000704d70112cf02000cab29c309861dcc83afb19f11e0e8b683f908898cc78db705f5cdbcd6d302d8aeed84bd01cecfa7e98b6c9dad9ed53198fda59b1dc297fcdd09ebb2d49f099fc8b2d108ace391cd038ac2e69b02e4a185ef01ecdba3dd5b000601b901a09ae323eee6b113b7aa9b0a96f1c50f000501b901e3aacd0183959b6fa881258dab1ffdd116a1cd13000701b901afe102000601b901d71ff3220cab06001a01b901ce0100050988010caf29c709861dd5cfd4bc9311e6c9b2d7a5088bdbc5cacb05f7c390f2b702d99ec1ee9901cf92a7c28f6cc0b9a2d131a8f78fdf1dcbe189b909eecb839309a2c8969d08afbdd8e9038bc2dcdf02e594c8a301eda884b957000501bc0147b7a88723fab6fd13bdd0df0a9a988110000501bc01e49de90183bfdf6fcc8d2599af1ffdd116a8e913000701bc01b0ed02000501bc013deb1ff3220caf07001a01bc01c50101000012a702000cbd29d509861df79ad6a2a911fadce6faff0894f080a0d105fe9ef7d3d502dca5aae09b01d0fce6b9dd6dbba3b0c331e0e1c4cd1deda0f5fb09f9e0a7a909ad87b2e708b8fad28b038f82bbcd02e8a8f0d901efb4d6fb60000601dc018896c524a3918713d3d7cd0aa5ded30f000501dc01e7b18b0184d4cd70cab725c3bd1ffdd116c28b13000701dc01b4d702000601dc01b11ff3220cbd06001a01dc01a60102000014010d0e13052a011706180d07050e0000000207030741180218151209010c24000a05f2010cc129d909861e80e6fbad9d1280bde3ceab0897befedde5068094cbefb902dd94ffc9f701d1bfe692e16ddeafb4bf31f0dbaf911df6ea82d709fcf8d69d09b08796b343000601b4019082b29101f081b7d709000601b4019fa3e924aee1d313d9fe910aa9858f0f000501b401e8a4a70184ff9170eec325cfc11ffdd116c9a713000701b401b5e302000601b401c51ff3210cc106001a01b4019d01000601b401c729df09861e8f99b2fdcb12898f9ecbad089bb5bcb9c30683858a998f02debcbee8c101d2a4a5d8a76e9381bab93288d28ef71e8597d5e10a81dd9ccb09b4c6ebe542000601b40191c2a3f701f0f4c8e109000601b401c1f7df24c09ac513e3b7f70aadfee90f000501b401e9d1910185bef771a4d525e1c71ffdd116d49113000801b401b501000601b401e31ff3210cc706001a01b4019101010000000cc929e109861e93ffc5c385128bffdcf583089cdcfbd88d0683fff4a78102def4a99daf01d2c5e5c4e96ea4c7bcb73290cf84991e89fc9c8f0a83a9b48509b686ddcb49000601cf0192829f9901f19af98f09000601cf01cdbeb124c682eb13e6cb990aafd2870f000601cf018adf0185d49971b6db25e7c91ffdd116d7df12000701cf01b7fb02000501cf013eed1ff3210cc907001a01cf018d01010000160e065a270b0409060201010c12000501c001010700810000128502000ccd29e509861e9dcbeacdf91291e0d9c8af089fabfa95a10685f5c8c2e502dfe3fe878b01d388e59ded6ec7d3c0b332a0c8eedd1e93c5a8eb0a86c1e2f909b986c19707999be89703938295dd01f1e7d9eb0183cd8ef148e4cbd524d1d3b713ecf1dd0ab2f8c305cad28b02eafdfb0185fedd71dae725f3cd1ffdd116defb0cb0a106b2dd03b98701dfa574fb3f811ff3210ccd0ad109cd0983038101e701a5694d372321150f0b07050301131284010201bb00350101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1361,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block85 (.nil))
      21 1919 0x808011801018e0a21051a0d0604020e0000000c02080101180e080218181601250206010201011428000b088001b328cb09861bac92d6ea8710b48b9abfd10bdc8880d28307bacaf4e2df05bc83de959b03f482d5c68102be98fca0f501bef5b0fa936480c4a7cd2dbab6a9a31ba386ff95098bd7d58708c5cf86e907dbc6b98502ecc582a302c997bdd701dadcce9562000501c10141eb8cab2191f4c911faa6a309b3efbd04ddfeaf02c8aa857999a36db8d722a4b31ffdd114c98527000701c1018ef902000501c10138ff1ce7240bb307001901c101159f0101000014f702000bbf28d709861bc8f7c68ae310c5ae90b9d50be8b39e84cf07c2b7f09a9b05c1e4dae8c702c0e7fade8901c0beb0859f64e9e8b3c12deaa3e8ef1bbfe2a5a90995a0e1e308ceceb1cd07e3d68ed902efc4e5ef02cbf284f301dcc2f0a967000601d901b0b49721b4e6ad128d99ef09bde2f104e2fcab02cb83d97a98ef6eabf322c8bf1ffdd114ded926000701d901929d02000601d901bb1ce7230bbf06001a01d901f601020000181306190f04020305012a020a0b01011016000806b501d702000bc928e109861be0f6a2e68510d3e0c88a830bf2d7a199b907c8fdacb38d05c6caedae8102c2ff8ee6af01c1e5efa3e965c1c6bdb72e9294b3991bd7d9858f099d9dd78508d68deacb07eab8c0df02f284ce9902ce92eaf501de82e28f60000601be01ea95b121d1efeb129cfa9909c6838704e78ffd02cda3df7b83996f8bf522e6c91ffdd114f0df26000701be0194fb02000601be01ed1ce7230bc906001a01be01d60100050bad010bcb28e309861be5dcb5abbf10d6d186b3d90bf4debbb79b07caa4ebd1d705c7c5d7bbf302c3b6f99b9d01c287af90ab65d38cbfb52e9a91a8bb1bdcbdcbbd099ee9eebf08d7cddcb107ebe5e4ad02f2c4c9bb02cecccc8f01dea992bd5d000501be0142f5dc8321d7d89112a08dbb09c7d6a504e7faa702cdddad7b98bb6f9f8f22eccb1ffdd114f4ad27000701be0195c102000501be0139f71ce7230bcb07001a01be01cf01010000000bcf28e709861befa8dab6b310dcb28387850bf8eceff2df07ccf3ea8eeb05c9bbabd7d702c4a6ce84f901c2caaee9af65f698c3b12eaa8b92ff1be686d89909a2829db308dacdbffd07eec0abc902f3c4bfff02cfc08ec301def5f39963000601e4018ce9a721e3a8dd12a6b3ff09cafce104e9cefb02ced0c97bc2ff6fc5c322f8cf1ffdd114fbc926000701e40196cd02000601e4018b1ce7230bcf06001a01e401c3010100001602101f0a271817080e01030c0000001007011e1101080d1b0315010c22000b058c01d128e909861bf48eecfbed10dfa2c1b0db0bfaf48a90c107ce9ba9adb505cab695e5c902c4deb8b9e701c2ebeed5f16687dec5af2eb28888a11beaeb9ec709a3ceb4ed08dc8db1e307efedcf9702f484bba102cff9efdd01df9ca3c75c000601d50198aff921e9918312a9c7a109cccfff04eab9a502cf8a977bd8a16fd8dd22fed11ffdd114ff9726000701d501979302000601d501951ce7230bd106001a01d501bd010100001107010a31100248020c05060c12000703b80114b102000bd528ed09861bfddb9286e110e583be84870bff82becc8507d0eaa7eac905ccabea81ad02c5ce8da3c301c3aeeeaef566aaeac9ab2ec281f2e51bf4b4aba309a6e6e3e108df8d95af07f2c896b302f584b1e502d0edb29101dfe984a361000601df01afbd9d21f4e1cf12afede509cff6bb04ec8df902cffdb37c82e56fff91238ad51ffdd11586b326000701df01989f02000601df01a91ce7230bd506001a01df01b001020000150b0301101e02121d01181305020c0703011218000501dd01010700810000149f02000bdb28f309861c8c8dc9d78f10edd4f981890c85988da5ab07d4e0e5c6a705cf9ca8ab8302c6f5ccc28d01c493adf4bb66dfbccfa52ed9f8d2cb1c82e1fead09abcbaa8f08e3cceae107f6d0819d02f6c4a3cb02d29ad5df01e0dc95ad67000501d80143d2919322869ac112b9a7cb09d4f09504eeccf702d1aa9d7cc2cb70b8df239cdb1ffdd115919d27000701d80199f102000501d8013ac71ce7230bdb07001901d801149e0102000065100201200f1915020d0804171405011017000a0386010be728ff09861ca8f2b8f7eb10fef7eefb8d0c91c3aad7f707dccde0fde305d4fda4feaf02c9c4caffa101c5dcacffc767c8e0db992f89e692971c9fbda4c109b594b6eb08eccc95c507fedfd6f102f9c4879702d4f59cfb01e2c2b7c15d000601c10197b8ff22a98ca512cc9b9709dee3c904f3caf302d483f17dc29771abfb23c0e71ffdd115a6f126000701c1019d9502000601c101831ff3230be706001a01c101fb0101000013db02000bf3298b09861cc5d7a898c711909ae4f5910c9deec88ac307e4badcb59f05dadea1d1db02cc93c9bcb501c7a5ac8ad368b284e78d2fb9d3d1e31cbc98cad509beddc3c708f5cbc0a90886efacc502fcc3eae302d7cfe49701e4a8d9d50183cd8ef144dce0eb22cbfe8912df8ee309e8d6fd04f8c8ef02d6ddc57ec1e3729f9723e4f31ffdd115bcc50cb0a106b2dd03a0b901dfa574fb3bbf1ff3230bf30ad109cd0983038101e701a5694d372321150f0b070503011313da010201c400270101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1361,1,true⟩],1381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block86 (.nil))
      23 2510 0xb010313051601801002160218020c09021012000a0396010601d90119f18383d5b10fc3e89be6b70b8bef81c9950787c6d2ba9918000601c10103d9a580c38706000601bb01029bfccd8ed106000601b50101818a8be3df06000501af013c9ea7d0d705006501aa01270ae503001a039601df010bf3024dd3898b80930ae527fd09860596cdb3f7bd02ad97c693b301b4daf6f2855ed499da9b2b83aecbf519e8b5c79308cdbcc2b1088b93b0df07a6e0cca302d986baf502b7caeee101cf83f0935e8db2fd3ea8c9ad1faf90ff10ffb6f508f3c1ab04bdcbc902b6e3a372dbf567cbe120b9e51ffdd113bca308eced05e3a902f9cf0184000501ec0135f91ce71f0ae507001a039001ef010300000a080e171b13041716060c060312000c0dfb010601d9011a9c9aaac6bb0fdddcccddbd0b9eafedd5870793aa8bcdb3059f9eeef4bf03dfbacf9cad24000601b501029fd6afc49b06000601af010182e1b8c1f506000501a9013d82e7969d05006501a4012701001b01a401178b010bc9024ed4ceffd3b10af7288f098602b18e83ef9101b788b5c2d75ff28fec892bcb92eba71a93bec0b108dbea95bb0898d2b0f507b2f88ce102ddc690a702bbd2d9cb01d1dda3b15faab2ff3f90c58f1fe3bbd5119be4a70982aeb904c588c302bae9e1749ba768f8cb20eff71ffdd113dce108fbcf05e3a902fec57f000501d50136d31ce71e0af707001a02f401c5010300000006000601da011ab49987a1dd0fec8f84adeb0ba8d3f0e9f10799efc7e6a505a48581b9f903e2f1a5cdfb02b3a597f7b702a1ddc9e1fd30000601aa010183d98aa0f306000501a4013dbad1cb8b050066019f01270b8103001a03da01df010bb3024f9ccb95e5970b812899098601b8aff4e1a160c9edf5ff2bf383b5d11aabb5a09708e3e78add08a091e9f307b9dabee702e085f8d102bdf3bfcd01d39d959744000501f7013fcaa6a92080c59311abc4d1098acecf04c99c9502bd89e77585d169d8cd218e811ffdd113eee70983e905e3a90381a330000602bb01851ce71d0b8106001902bb010baf010304000604bd01000b8f28a709861ad5e48987f31080a2b8d1c50bb786a8ba9f07a38482bcab05aae0e89b9703e7d7b893b502b6ac80e9b902a4ce888bd301ba9ab3d8ef018580c9bfbd61c4d883f13e88e6c8a52caaedeabf1accf58cd908eefcaef308aad186bd07c397b88907999be89702e3c5d7bf02c187e88302b389a2dd01d5a9e7d901c0d1beb501b89f94eb0198b0939b0189ccbeef0193000502c60160fbddd757c7f9bb53dfcfa5478df7f3409b94e73db586f932e5b1892deeeaa52bef84fb20a99f9d1ebcea9f1d97fde91bf59ab71bc2bfe31aa982fd13b2acab11c1cbbf10dff6a10ded8db10cc191ad099695a104cf84bb02c09d89769abf668bdd21b88f1ffdd1148889098fa705e3a903858d740006028201cb1ce73e0b8f06001a028201a5010b93020200000b08030806400f033e01010604010e0000001708031a100830030626010c090428000c05a7019328ab09861adfb0ae92e7108683b5a4f10bbb94dcf5e307a5d380f9bf05acd6bcb6fb03e986f4a7a102b79bd5d39502a5b7ac97c701baddb3b1f30185b0b6ff8961e7e487ed3e9f9190d12cbae7d5831ad6be99b508f294dde708add0ea8907c5f1ffa502e4c5ce8302c1fbaab701d5f6c8b573000601d701b2a28b20b4efe911c7f2830999bbdd04d0d98f02c190a576c583668bdd21c4931ffdd1148fa50992cb29000501d7019901000601d701df1ce7270b9306001a01d701950101000001070081168f02000b9528ad09861ae496c0d8a11088f3f3cec70bbd9bf793c507a6fac0988905add1a6c4ed03e9ded2b19702b7d3c0888302a5ebfe9dc101bafef39eb50185c8addeef61f9aa89eb2cc2e4caa51adba2dfe308f3e0f5a108af90dbef07c79fa2f302e585c9a502c2b58bd101d69cf8e37c000601d301bde8dd20bad88f11cb85a5099b8efb04d1c3b902c1c9f376daa5668bdd21ca951ffdd11492f309949d05e3a90386df2f000601d301e91ce7260b9506001901d301168e0102000015ff02000b9928b109861aede2e5e395108ed4f0a1f30bc1aaabcf8907a9c9bed59d05afc6fae0d103eb8e8ec58302b8c394f1df02a6d5a2a9b501bbc1f2f7b90185f89b9ebb629cb68de72cd2deb4e91ae4ebecbf08f6f9a49508b290bfbb07c9f9ea8f02e685bfe902c3a8ce8501d6e9d9bf79000601f201d4f68120c6a8db11d1abe9099eb5b704d3988d02c2bd8f7784e9668bdd21d6991ffdd1149a8f0997c105e3a90387eb2f000501f20137fd1ce7260b9907001a01f201fe01020000691a25062a1206090e010d0c0c0000000a0509210e012c07152a020102020e24000b03ad019f28b709861afc959db3c31097a6ab9ef50bc7bffaa8af07adbffcb0fb05b2b7b98aa703ed95a8e2e502b9ead490a902a7f398bba301bca6b2bcff62d18893e12cead594cf1af399bfc908fbddeac308b6d094ed07ce81d4f902e7c5b1cf02c4d5f1d301d7dceac968000501cd0140f7c9f720d7e1cd11dae5cf09a3af9104d5d78b02c3e9f977c4cf668bdd21e89f1ffdd114a4f9099cb705e3a90389bd30000601cd019b1ce7250b9f06001a01cd01e70101000015cb02000ba728bf09861b8fade7c9ab10a2e8a4c5cd0bcfdce39fb707b2ddf9aba305b6a2e1c1ef03eff4a18abd02bbc9fde3e102a9c5e0d38b01bdacb1ef876397a09bd92d8ac8e9d71b86abd98109828ec8ab08bccfdc8507d3b6e3b102e9c59ed702c6bcf6bb01d8f6ac8172000601da01a5e4bf20ef82e511e7b2d709a9fc8904d980b302c5d0b17899d76cc5bb2280a71ffdd114b3b126000701da018bd501c9d169cf38c31ce7250ba70e001a01da01ca010200003c01500413070307040305010c12000a03aa010bab28c309861b98fa8cd49f10a8c9a198f90bd3eb97dafb07b5acf7e8b705b898b5ddd303f1a3dd9ea902bcb9d2cdbd01bdefb1c88b63baac9fd52d9ac2d49b1b8ff4e5dd0985a6f79f08bfcfbfd107d691aacd02eac5959b02c7b0b8ef01d9c38cdd63000601df01bcf1e320fad3b111edd99b09ada2c504dad58702c6c3cd78c49b6cebef228cab1ffdd114bacd26000701df018ce102000601df01d71ce7240bab06001a01df01bb010100000a0301010529021602782808020d08021016000701cc0115b502000bad28c509861b9de09f99d910abb9dfc2cf0bd5f2b1f8dd07b6d4b7878105b9939febc503f1fbbba89f02bcf1bd82ab01be90f1b4cd63cbf2a1d32da2bfc9bd1b94d9ac8b0986f38ed908c18fb1b707d7bece9b02eb8590bd02c7ea9a8901d9e9bd8b0183cd8ef141c8b8b52180bbd711f0ecbd09aef5e304dbbfb102c6fd9b78d9bd6cff892292ad1ffdd114be9b0cb0a106b2dd038da701dfa574fb38e11ce7240bad0ad109cd0983038101e701a5694d372321150f0b070503011315b4010201c500270101000100
      (by decide) ⟨690, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_07Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1361,2,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 228 0x109b020100001093020a0702030409271816121c0110040701101a00051a01fb0211060118090f29020101032b0909070201021400066201f30100051f01ed02160a2a1712040102320d020205010e050feb1400052301eb0100050601db0100051d01cf020a0d033a170e1819020f07010c050fcd1200054701c10100052001b702140b0d180c0c06100101181701030409080112050200000fa51b000506019501000521018f0217181808051d02020101012d0303150110050f8d020300000f8b1c0005060189010005060185020100000f83020100000ef702010f00430101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1361,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block88 (.nil))
      35 318 0x129102010000128702090b0501180407090411073005140e0512851b00051901fb020e041d190908041a18010304030f0e0511f91400051d01f702190317191809083004030306080401010101120511f51800051701eb0203170c1016661202062a05140c0511e91200054101d90100050601b30201000011a9020204010e0919041d080104013d010804100502000011a10202010114041503185f122611030c060102011205119f02030000119d0221380704200b010d060203014900065e01f50100050601ef0100053201eb0201011f110f0911020302121c07141000061601db021c080c0c072108110605290f010c0e1100052601c90100050601c70100050601b70201000010ab021e082b02023f0102060101020c0502000010a3020118180b0d541e020301140a1203090d100510a102033200430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1361,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block89 (.nil))
      37 257 0x140100057e0114c1020e0905070d172e0318250702010211000501d80114b5021a100f3d03010c0c23020b010c0514b10203000014a3020a2c0418670907011c14130401010e0514a102173911051519090b010502010c05149f0205000013ff02021f0414110c0b0130020a0702010102100513fd0203000013dd5e00050601c70100050601a901000506019901000506018f0201000013810700051d01ed023311070908132101020206110c0512eb1200051f01e30100051f01d1021904240c5621020111071a05050d0e0512cf0203000012c91a00050601a90201000012a1020a0501102113181d0c0b010d0b010e05020000129502011f00470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1361,2,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block90 (.nil))
      33 335 0x18ab020608080c0e1530141e0d010108100006018a01188b0201250c010c020a11041b111405030301100518871700051f01e5021a080c0706191811040201061101180213010201140517e10203000017910210070218151b18090c1902020a0603041005178d3500051f01e50201000016ab0214470312030401011912050112070e0516a91a00052b019b02221a1018110431040a01040104031000053101169302120c2a14272a041407010a0516910203000016831700051c01eb02120b062f010d0c1502010e2f08040e0502000015cf0201000015bf021c0318186004142e041501010c0515bd2e00051b01b90205031816021204027105020e270d0601100515b50203000015a302050211061404012d02310c01020201030202120502000014fb0201000014db02020502150311019301030c0c1a05120e0514d70203000014d3020158003f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1361,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0x109b020100001093020f0112032b0a15031e15060e01011700061601fb022609042a0302011816020306030d0e1100056001f30100052101ed021b05181305081004120101390707010110050feb1600052701eb0100050601db0100052101cf0218040e061c141601012e08030705030110050fcd1600053d01c10100051801b7020c06300c3b0e0a0a0f010a050200000fa51300050601950100051f018f025b051104031818040505020107010e050f8d020300000f8b1a0005060189010005060185020100000f83020100000ef902010f00430101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1361,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block92 (.nil))
      35 343 0x1291020100001289026b0b0212100e10081701300a0704030110051287020304051646190501ae030e01010c0512850205000011fd0208110609203001300902010405010102100511f94a00051701f90205051220780a260f12010e010c0511f51200051901ed020b070214080d23182613070107010e0511e91400053901d90100050601b30201000011a9022006086a1b060206020301020c0502000011a10208162618140305041010110708010e05119f02030000119f02032e06180d040729050b010901034300082401f50100050601ef0100053401ed021203011b06160410080d3c0706010101101300051601dd02110708101e0a1504060118210a060e1100052c01c90100050601c70100050601b70201000010ad021107101603072905010118110706030c0202120502000010a3021903081011060118150329030409030401060101140510a102033c00430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1361,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block93 (.nil))
      37 281 0x14c70201000014c102360901103004240a070906010c0502000014b5020502180c0c1019040317071209100e0514b10203000014a302200a21012d02290a0808020103010e0514a1021801070a214d041301090702030101021005149f0205000013ff0204310116020707090112060413041501100513fd7800051f01df0100051f01c9020f07060d2340070115030a0205080e0513c70203000013a91a000506019901000506018f0201000013810700051d01ed022d031012041b0403181d0f050c0512eb1200051d01e50100051d01d30243050f11131a1b09030902020c0512cf0203000012c91800050601ab0201000012a1020a020c0c0b0c0108051c072e05060d0101011205020000129502012300470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_07Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,false⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_07Block94 (.nil))
      33 362 0x18ab0222050718021206160211060108091f02070d150007019d01188d02010402150311051802760c0e2a0202031005188b02150d0d0115330a0d16050601070501010101120518870205000017e50224087a0f0902062f13010a0517e10203000017910201010c0d110718581f0118150201090905021205178d6000051d01e50201000016ab021c2f0e2316170302130102010c0516a918000537019b02020518020b0c2a06160102180207010602040201140502000016930230180d080318160216020a0b03021403100516910203000016833800051e01ed02111f0f07023a02240207010606010101100502000015cf0201000015c10206180a0b2c041307011d050205040301100515bd3400051901b9020d08020e0b182f012d010b0906010e0515b50203000015a5020b0e0e201a111720020403100c0502000014fb0201000014db0208020201151b1674130b18090f010e0514d70203000014d502014f003f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankEight1155Head1229component_07Block96 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons rankEight1155Head1229component_07Block81 (.cons rankEight1155Head1229component_07Block68 (.cons rankEight1155Head1229component_07Block55 (.cons (rankEight1155Head1229component_07Block42 hcut04) (.cons rankEight1155Head1229component_07Block41 (.cons rankEight1155Head1229component_07Block40 (.cons rankEight1155Head1229component_07Block95 (.cons rankEight1155Head1229component_07Block91 (.cons rankEight1155Head1229component_07Block87 (.nil)))))))))))))
    29 710 0xe070f080413050e070313181d0b01010b01120000000c01240b450c1f0a081f000a069f010601d80119cfb881ef9b0fafd4e7c2dd0afdbcc9f8e706feb297e49318000601c00103d4beedfdcd06000601ba0102998c8ee4fb06000601b4017fe2ccc59505000501af013bd092d3bd05006501aa01270ad703001a039b01a5010c97024ceea885cdd10ad727ef0986058ff1cd969f02aa90dda1b101b2f0b7fab75dd9afcca92acbc4978719c6f5dad108c2a79e9b0880d49495079da3d38102d5c6dc8702b4b6c6ab01ccf79dd15d93a4df3dd7daef1f86b6f510e9b08708e7fad904b7e3a302b3d08171c78766c5ab208fd71ffdd113a38108e1af05e3a902f5e50184000601f101b31ce71f0ad706001a039b0192010300002f0209020c140515030c0c180d0c0e140005038a01010700810000188702000a000601d90119ddeab9bfc90fb8a6a2bfdf0b83d298d28d0782a8d5bff118000601c10103d6c6889baf06000601bb01029aaa84f6e906000601b5010180aab0e4c706000501af013bf1d2bfff05006501aa012701001b01aa011886010c87024d99bfacbedb0add27f509860592e28bbff502abb89cbffb01b3d4f7bffd5e8e81d2a32ae3baf6ed19d5a3addb08c78be4c9088593e9c707a1abbdeb02d786cded02b5e3e9f901cdeaaedb5dc7cfb53dfaaee51f97efe710f2e9ed08ecf4b304baa2a102b4fceb7286ed66fef920a1dd1ffdd113adeb08e6a505e3a902f7b701c9d169cf35d11ce71f0add0ad109cd0983038101e701a5694d372321150f0b07050301130c83010401ae001001860115c5020101010202120304451209480d3a19090f01120515c102030000159102010000158302150504082220152a091101070c051581024602180f010829060110080e031004040701120514ff0205000014fb5300050601ed0201000014d9020a0b0105010a1c09191502090e190119100514d702031e00390101000100
    (by decide) ⟨654, rfl⟩ (by decide +kernel)

theorem rankEight1155Head1229component_07_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1229component_07Block96 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H2_R2_H4_R1_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1319,1,false)] 1321 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1321,1,false)] 1323 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1327,1,false)] 1329 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false)] 1429 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false)] 1309 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1229component_07_closed hcut01 hcut02 hcut03 hcut04)
