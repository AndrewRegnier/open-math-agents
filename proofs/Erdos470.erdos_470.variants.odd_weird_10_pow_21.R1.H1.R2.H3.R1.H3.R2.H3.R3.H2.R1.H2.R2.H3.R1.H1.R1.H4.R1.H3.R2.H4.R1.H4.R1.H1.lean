import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H3_R2_H4_R1_H4_R1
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
  private theorem rankEight1155Head1231component_07Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1427,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2012 0xdb92b95098614a9c8c882d3099ec3f298bd06e3989880f1038a96d0ddbf01ecc0e3d1d97bf195dbc738a7e6fb8921e4d7b09f0ba1c7e5b50ac8c7eab1098ee4c4c503c2eda3bb0384f6ec9701e9addac17afaf2b356000501b201addba503000901b20186c3f303000501b20195f2bb56e3ed28b8b918a1ef0c000701b201d6cb02000b01b201b901001a01b201b3010005048701b102000dbb2b97098614accbc68ca9099ff3e5d78706e49997aee3038ad1a1f2ad01ece3fade9b7c83ccbdc538b09790ab21e9dad6cd0ba39e9cef0aca9183a30990928c9f03c3b0abe10385b0d9b501e9d0b5d37b8d97c940bfd6f923b2fcbf11cbc6a164000501ac0187a48903000601ac0188e156e3ed28bebb18a5bd0b000701ac01d79102000901ac01200dbb03001a01ac01b0010200000fa502000dc52ba1098609a6e3a78ff906e99e94949d038cf6b7dad301ee93ee9ce57cdfdea7bb38da87fad52282eb96b30babceb2910ad1feffdd0996f5f2e103c5ffd59f0387d1fbcb01eafdfdad7be8d1b740edd5a923cda2c111d88bd1099bb0ff058b84f76c000501a90196f89f56e3ed28dcc518b7c30c000701a901d9ef02000b01a901c501001a01a901a4010006089201cd2ba9098609aca2f58aa106eda291cbe5038ee0fcae8b01efa0caceed7da9b9afb338fbc8cfdd2296f8afeb0bb2a88ff90ad8a3e3a5099cac91c903c88bf6b70389b9b0c301ec88e9f57cb1e68f4193fed123e2a7a911e2c5b95a000d01ac0197d1b756e3ed28f4cd18c5fb0c000701ac01dc8702000b01ac01cd01001a01ac0199010100000f9302000dd32baf098609b0b2cfc5ff06f0a58fd5bb039090efecd501f08a8ff4b37de0ddd5ad3994d98fc322a682a2f50bb7abb6a70adcffadfb09a0b4e8d703c9d58fa9038ae6f89d01ecf0fbab7ce8d5d141b0ddcf23f28af711eab0e764000e01d30194a956e3ed2986d318d0e50b000701d301ddd902000b01d301d301001a01d30192010200000b080419240c080a040101230c100914000506ef0111122e0b0d180101010f21190c0d000b06df01d92bb5098609b4c2aa81dd06f3a88ddf910391c0e3ab9f01f0f3d599f97e9881fba739ade9cfa922b58c95ff0bbcaedcd50ae1daf8d109a4bdbfe503cb9ea89b038c94bff701edd98ce17d9fc59341cdbccd2481eec511f29c955a000d01a50198d79b56e3ed2998d918dbcf0c000701a501dfab02000901a5011f0dd903001a01a5018b01010000000ddf2bbb098609b8d284bdbb06f6ab8be8e70392f0d6e9e901f1dd9abfbf7ecfa6a1a139c6fa8f8f22c49689890bc1b283830ae6b6c3a73d000601a201cce7c18d0294be8dbb09000501a20141ea9bcb2491d29311fa87c30c000d01a201999a8d56e3ed29aadf18e6b90c000701a201e0fd02000901a2011e0ddf03001901a2010f8302000507f201ef02000df12bcd098606ffb48685e9039780b1a5c701f499eab0917ff593938f3a92abcec122f1b3e2a70bd0bbf68d0af4c9a3a934000601a301d1c38be301f0f9d2b909000601a301c0b8c524c0fcfd1291c9cd0b000d01a3019ae2e356e3ed29e0f11986f70c000701a301e5f302000b01a301f101001a01a301ee010200000ee902000df72bd309860782b7848fbf0398b0a4e49101f583afd5d70180acb7b9893aabbc8ea72380bdd5b10bd5bf9cbb0af9a4edff3b000601a001d38ca4d501f1e1e3ef09000601a001dd97c324d0e0cb1299b4fb0b000e01a001a5d556e3ed29f2f71991e10b000701a001e7c502000b01a001f701001a01a001e80100050493010dfb2bd709860784b982eba30399a5c78ded01f5c9ddeedb0180d1a4fd853abc9cb8eb238ac4a28d0bd8ec8baf0afcb79fe332000701cc0192b5a101f2a79a9308000601cc01f0ac9724dba2ff129ed1ef0b000e01cc01d2a156e3ed29fefb1998fd0b000702f301e8d102000b01cc01fb01001a01cc01e301000501cc01011b0617051a030402033018010e0000001904011217072d0101012b11090201011022000a04ff010dfd2bd909860785ba8299950399e098a2db01f5ecf4fb9d0180e3dbdf833ac4ccce8d238fc7c8bb0bdac2c2e90afe80b8d532000601a701d4d5bdc701f2c9f5a509000501a70142f9f6c124e0c49912a1a0a90c000d01a7019be8c756e3ed2a84fd199ccb0eafbf06dab703e99715000a01a7010dfd02001a01a701e101010000010700810ed502000e892be50986078bbffeacc1039cbfff9fef01f7bfffc6a90181d2a4aaf73af6edcdd923addbaecf0be4c98fc50b87b7ce813f0006019a01d7e7efab01f49a9891090006019a01b3b4bd22f1baa712b0f7850b000d019a019ceeab56e3ed2aa98919b29f0c0007019a01d0a9020009019a011d0e8903001a019a01d401000502b1010e932bef0986039ee595889501f8eff384f30182aeb694ed3ba0deb88323c6ebeeb50becf9a4e70b8fa5cabb2c0006019701dab798e901f5c7dfeb09000501970143e3a88f238a9ffd12bdffa70c000d0197019ddde956e3ed2ac79319c4a50c0007019701d2f30200090197011c0e9303001a019701c9010100000ebd02000e9f2bfb098601fac2fdcfff01839cfee0e13bd2ffb7cf23e4ffd4c90bf6fff1c30b98dcdfe707c7bb989703ddc9cacd01f79882d7018a9adef1449ce68b23a880b111cbc6a1099bb0ff04988ad102c1d397019ee3cd56e3ed2aeb9f19d9f90cb2eb06dab703d5ff01ea8f7ad143a921b91b0e9f0b9309cf0983038101e701a5694d372321150f0b07050301130ebc0102019a00350101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1427,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block0 (.nil))
      25 2053 0x10cd02000cd32aaf09861feefb9bcea7138fb0aa95b108d8b8f0a0ff06afe5b8dcbb02f2e8a5b5d501debec9d3b374c5acd6ad34fccebec31fe4af8bf50acc8fd9a709f8b2f4fb47000701b40190fca901febdb0ff08000601b40196bbb926c7ae9b13fabee10aba88bf05c186cd02ecf6d7018d81a97290f92685d321000701b401b08b02000501b401b301000b01b401d301001a01b401cc0100050ad1010cd52ab109861ff48098b3e11392b3a89f8708d9e8e3dfc906b0e6b88aad02f3a2f6cac301dee1e0dff574d7e3b8ab3584fed3e51fe9b2b2a30acde690e109f9fc8ded43000601e601a8d484cf01fee5cfc909000601e601a284bf26cdbacd13fdd2d70abbdc8905c1f68b02edb0b1018d97cf72a2ff268bd521000701e601b1dd05e4c303a1f508000b01e601d501001a01e601c901000507ec010a04011201053015022d04090e0d0006039d01190230031b06070201011913050b0109010101011415000b04de01db2ab7098620838f8ee48f139bbca2bc8908ddf8be9ba706b3e9b6948302f4d2ea898d01dfcba685bb758f87dea5359e8f93cb1ff8bca5ad0ad2e9b78f09fed7d8c342000601b701aa9d9dc101ffdeaba7018a9adef149c4dfd126dfdfe314878eb90ac0d6e705c4c4c502eeddbf018ddac172d991269ddb21c493148fa50ab6d305e4c303a3bb01c9fb69e537df1ced210cdb4b001a01b701bf0101000010af02000ce52ac10986209ca7fedfb113aacb98ecb708e4e7ffd49906b8eeb2f9bd02f6f7fff1b301e0fb99c48575eb99c89b35c7fffdf52091cce5930adb99ccb10a86c5d4fd4c000601c901acecc6ff04000601c9019ec692b704000901c901b291eb03000501c901dcfbad03abddfd018ec9ff7affab56e3ed26bbe5178aa317000701c901bfcf02000501c9013ff921b9210ce507001a01c901ae010200000e0f011818051f0801020130150201011016000701d901108f02000cf92ad5098613c8e985cd9308f2c782c5fd06c2f8acc4b102fbc2abc1ff01e3db80c19977a3bd9c87369be1d2c920c3ede4df0aebf9f6f50a96a1cdf141000601d801b28b99fb04000601d801a0be8b9304000901d801d6dc9703000501d801e7bde103b0faf10190a8fb7cbfd756e3ed26f7f917aeaf17000701d801c58b02000601d801dd21b9200cf906001a01d8018e010200001301041218061302033002070f12000505e6011801030e0c1803260205182c01040e000b05e6010cff2adb098613d1f1ffea9508f6d6dd81db06c5fbaace8702fcf29f80c901e4c4c5e6df77dae1c28136b4f292af20d2f7d7e90af0fd9da30a9afd98c73d000601ae01b3d4b2ed04000701ae0188bc9503000901ae01e1d8f103000501ae01ead1d703b2c3c70190ebed7cf9b156e3ed2789ff17b99917000701ae01c6dd02000501ae0140fb21b9200cff07001901ae01108502000605e701832adf098613d7f7fbfdc108f9b6c3feef06c7fda9a9eb02fde7c1aaa501e58af3ffe377ffcf85fd36c5d2bcf320dcfea4c50af4aa8c970a9e8fcaab3c000601b101b4dac3b904000701b101ba87c103000901b101e981ad03000501b101ecdefb03b3c9ab019198b97d9fed56e3ed27968317c0b517000701b101c7e902000601b1018f21b9200d8306001a01b101ff010100000ffd02000d852ae1098613dafafa879708fae6b7bdb906c8fea8d7dd02fea292bf9301e5ae8b8ca5789285e7fb36ce82d29520e281caf30af680c3d10a9fd8e39d07c7bb989703b59dcbdf02c2beb2dd01a1d2ed9757f9dfa52e88f4fb17ecd5cb0cc89ff306ede5cd03b48c9d0191aedf7db38b56e3ed279c8517c4830182000701af01c8af02000501af01419921b9200d8507001a01af01fc01020000000d9d2af9098613ff9ee2fb9f098ba5a1acb106d58aa0feb50383e1e0b9bb01e8d4a0a2bd79ef96ffe337b2c4d1ad219ea9979b0b8a8ddd890ab2c78df508fbe6d8d903bbc2afa702feccf2f301e5c7dec578fae9ff5b000501d901e48ab903000901d901fc81bf03000601d901baa756e3ed27e49d17efab0b000701d901cef702000b01d9019d01001a01d901d90101000020010e012808150a053007030e12000512011c052c0116150401151b02090d0d000d038a01a12afd09861485a4df8ecb098e8588a9c506d78c9fda990384d782e39701e99acebbc17a9484c3df37c3a4fbf121a8afe3f70b8dbacbfd0ab5d9bfd908fec1e88d03bcc8bff302ffc0cdaf01e68d94e9799fb4ab54000501af01eecced03000901af01fdc1eb03000601af01e6f356e3ed27f0a117f6c70b000801af018301000b01af01a101001a01af01d3010005038a010da32aff09861488a7dd98a1098fb4fbe88f06d88d9f888b038591d3f88501e9bde5c8837aa6bba5dd37cbd5919321adb38aa50b8f9183b70ab7a2d8cb08ffefafe703bd8bc89902fffabacd01e6afeffb79b1d9c140bfd6f922f3ee875d000801db0104fea28104000501db0193fd9956e3ed27f6a317fa950c000701db01d0c902000b01db01a301001a01db01d10101000003010d0a1e220504020314041c0b0406100000001f05163a0b031a180f01060101010e28000a01b6010dad2b8909861497b6d3c8cf0996a4bda18106dd929bedc50387b6e9e0ab01eaedd986cd7b82cd8fd337f5c5fbbd21c6c3ca8b0b97c198d90abf90d5850986d396a903bfdaf1d703829bdce301e7ddb7d57a8d93af40bfd6f9238e948911cbc6a1099bb0ff058282ef02c1d3970194ecd756e3ed2894ad188c9b0cb2eb06dab703d3a701ea8f7ad143a921b9200dad0b9309cf0983038101e701a5694d372321150f0b07050301130fc3010101ac00290101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1427,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block1 (.nil))
      25 2141 0x11d302000c8d29e909861ebecd8befb912a5c7edc2ef08a8aca692e1068cc2cf96a502e2e48cdbcb01d4efa19dad6fc0aff0f332d7b8d69d1eb4bbcdab0a91bec4b909c1b18de5089a96ae890395e5d9f702de87ba8301f3bd82e15b000601d20181bee724f1fcc5138c85bf0a809ba105a2c8d302dd93890186f4f774b18324b38d21c49315ebbb27000701d201a7c702000601d201c11ced220c8d06001a01d201d201000501d2011311041110130202013c0b01010e0e000701e60111cb02000c9129ed09861ec8d785baad12abcde9d69b08ab8c8d8ff5068ec4cdf28902e3d9af85a701d5b5cfb6b16fe59db4ef32e89980e11ebec29a870a94ebb3ad09c4c3bfc9089cf1bdbd0396ebeac302defb94bf01f48dbff55b000601e90198d0f324fe95a91392adab0a83c2b505a4a7cf02de86bd0187a1c374d7bf24bf9121c49315f2d727000701e901a8d302000601e901d51ced220c9106001a01e901ca01020000172735011c1807010407020101020e000000040f0a15060f060b08031a18080e0201102800050101060ca3010000000c9729f309861ed7e5fbeadb12b4d6e3f39d08af9be7cbd30691c7cbfbdf02e589a2c3f101d69f94dbf7709cc1dae93381a9c0c71ecdcc8d910a99eed9db09c99f8a9f08a0fa94cb0398b583b502e0a8dc9901f5869bd35a000601e501bbac852590babf139be98d0a88bd9305a6f68902dfb3cb0187e4b56df3c524d19721c49315fdc10cb2eb05e4c303aaa530000507ef013cf31ced220c9707001a01e501bd01010000090c0201180b0d2904020613130502130103120000001a08121a06093f1417040126000d01df019f29fb09861eebf9ef80c312c0e2dc99f508b4dbb5c5fb0695cbc9b3a702e6f3e797a901d7abf18dff70e69ce2e133a2ea95cf1ee1d9a6c90aa0c8b7c309cfc3ede708a6b0b3b3039ac1a4cd02e290919101f6a795fb56000501df0146e9d09d25a8ec8713a8b8e50a8f8bbb05aab48102e19ab30188bdcd75de9124e99f21c493168bf928000701df01acbd02000601df019b1ced220c9f06001a01df01ad010100000f13430c0c1918020306010d0c00000001030429010c0960100e48010c22000a0bd9010ca329ff09861ef683e8cbb712c6e8d8ada108b7bb9cc38f0697cdc88f8b02e7e989c18501d7f29fa783718b8aa6dd33b3cac0931eebdff3a50aa3f5a6b709d2d69fcb08a98bc2e7039bc7b59902e383ebcd01f6f7d38f57000601b90180e2a925b584eb13aee0d10a92b2cf05ac92fd02e28de70188ea997684cd24f5a321c49316939527000701b901adc902000601b901af1ced220ca306001a01b901a501000601b901ab2a8709861f8a97dbe19f12d2f4d0d3f908bcfaeabdb7069bd1c5c6d302e9d3ce94bd01d8fefbd98b71d4e5aed533d58b959b1effed8cdd0aaacf849f09d8fb839308aec1e1cf039dd3d6b102e4eba0c501f898cdb756000601b901af86c125cdb6b313bbb0a90a9980f705afd0f502e3f4cf0189c3b176d1c5258dab21c49316a1cd27000701b901afe102000601b901d71ced220cab06001a01b9019501000601b901af2a8b09861f94a1d5ac9312d8facce7a508bfdad1bacb069dd3c4a2b702eac8f0be9901d9c5a9f28f71f9d2f2d133e5ebbfdf1f89f3d9b90aadfbf39309dc8db4f708b19cf183039ed9e6fd02e5defb8101f8e98acb56000501b90147c698cd25d9cf9713c1d8950a9ca88b05b1aff102e4e8830189effd76f8812599af21c49316a8e90cb2eb06dab703b0ed01ea8f7ad13deb1ced220caf3d001901b901118d02000507a7010cbd2a9909861fb7c4bef2a912ee8fbfaaff08c9a9f9f0d106a4dabfe3d502ede3a8d09b01dbbbcbc9dd72fad2a0c334a0bcd4cd1fad8ae5fb0ab9d8f7a909e78de39508badbe6f903a2afa18702e8f3f7d301fb82e0d157000601bc019797f72684a5f513d7e3cf0aa7f19105b7bca302e7fbf9018b8c8770cab725c3bd21c49316c28b0a9e8505e4c3039bdd30000b01bc01bd01001a01bc01f30101000010ed02000cc12a9d09861fc1ceb8bd9d12f495bbbeab08cc89e0ede506a6dcbebfb902eed8caf9f701dc81f9e2e1739fbfe4bf34b19cff911fb791b2d70abd85e69d09eaa094f908bdb6f6ad03a3b5b1d302e9e7d28f01fbd39de560000601b901aeaa832690bed913de8bbb0aab98a505b99b9f02e8efad018bb8d370eec325cfc121c49316c9a70aa1a905e4c3039ce130000b01b901c101001a01b901ec01000602f901c72aa309861fd0ddaeedcb12fd9eb5dbad08d099bba9c306a9dfbcc98f02f088beb8c101dcebbf88a773d6e48ab934caadbef71fc69ba5e10ac2898ccb09eefbdfcf08c1bfcdbb03a4fecac502eb9599e901fccbf9c356000601c001d1859526a2e3ef13e7c79d0ab0938305bbe9d902ea9cbb018bfbc571a4d525e1c721000701c001a69f02000501c001a701000b01c001c701001a01c001e1010100000107008110df02000cc92aa509861fd5e2abd3851380a1b3e58308d1c9aee88d06aae0bbf78102f0c38fcdaf01dd8ed694e973e99aecb734d2ddd4991fcb9ecc8f0ac3dfc48509f0c4f8c108c2ed959503a5c1d2eb02ebcf878701fcf4988d64000601b901dcce9b26a8f0a113eadb930ab1e6cd05bcd99702ead695018c91eb71b6db25e7c921000701b901a7f105e4c3039ee908000b01b901c901001a01b901de01020000000ccd2aa909861fdfeca59df91386a7aff8af08d4a995e5a106ace2bad2e502f1b8b1f78b01ddd584aded748e88b0b334e3bdfedd1fd5a598eb0ac78cb2f909f3d7aaa508c5c8a4c903a6c7e3b702ecc2e1c301fdc4d5a1018a9adef148f3e0a726b5898513f182ff0ab58de105beb89302ebc9c9018cbeb771dae725f3cd21c493148fa50aab9505e4c3039fed01c9fb69e537df1ced220ccd0b9309cf0983038101e701a5694d372321150f0b070503011310d7010101bc00310101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1427,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block2 (.nil))
      25 2224 0xbb3298f09861cdbed9c9a87119dc1c48fd10ca7aee7c28307eac0d992df05df95ec859b02ce95c8b0f501c8c091ea9369838fb7cd2fdec199a31cd2a78f9509c68d858708fad3addb07dd9493b702fe9be4c902c9dc86bd01e5aaa2df5e000501ee0141f8e7d922dfcefb11fe858109b5ea9f04fbafed02c8eeb77f89c96dcfbd22a4b321c49314c98509ac2900051096018ef902000501ef0138ff1ced230bb307001a01ef01b1010100001601010101210e0117143202010d06020301120000000f01020c0c1a22181818080d0101012a000d0ead01bf299b09861cfa8b88fae311afd3b8c9d50cb4a9a8b4cf07f2e08e8a9b05e59be898c702d0f5afae8901ca939cb59f69f1d883c13090e298ef1cf0baf5a909d093d1e309848ac38707e5a5c1d30381ae96ad02ccb795f101e79bda9b5c000601c601be9dfd238499a71290fcc509bfdfdb0580cce102cbc8d301808fad6ec2f122c8bf21c49314ded909b6d705e4c303929d30000601c601bb1ced230bbf06001901c601138f0200080ea70112f502000bc929a509861d93a3f8f68511bee2aefa830cbf8fb3e9b907f9cfcfc38d05eaa0e4fe8102d39ac596af01cbc38ff3e96acde9edb730bad383991d89cbb58f09d8c3e785098bf8bfc107ec89a8950383fdbfeb02ced8b88701e8e4f38d61000501c30142f88b9b23a2d7a112a0e09309c881cd0584fa9702cde9950180feeb6b9bdd22e6c921c49314f0df09bef105e4c30394fb31000601c301ed1ced230bc906001a01c301f401020300070ce1010bcb29a709861d98a8f5dbbf11c1e5ad83d90cc1a3e9a79b07faffc381d705eba1e4abf302d3d596ab9d01cbe6a780ab6ae0a0cfb530c38398bb1d8ecedbbd09da9a9ebf098dc1d8b307edb6efef0384c0c89102cf92a5a501e98d91d75d000601c20183d4a123a8e3d312a3f48909c9d5970585e9d502cea2ef018195916b9bdd22eccb21c49314f4ad09c0c305e4c30395c130000501c20139f71ced230bcb07001a01c201ef01000506c101e502000bcf29ab09861da2b2efa6b311c7eba997850cc5ccd4a2df07fddfa9feeb05eda3e387d702d4cab8d4f901ccacd599af6b858e93b130d3e3c2ff1d98d5a89909ddc78db30990d48a9707f091ffa30385c6d8dd02d085ffe101e9ddceeb60000601dd019ae6ad23b4fcb712aa9bf509ccfcab0587c8d102cf96a30181c1dd6b9bdd22f8cf21c49314fbc909c3e705e4c30396cd30000601dd018b1ced230bcf06001a01dd01e401000506bb010751040704010c170d07120c000000140403050345010618460a1a000b01e901d129ad09861da7b7ec8bed11caeea7a0db07ff8f9dbdb505eea4e2b5c902d58589e9e701cccfeca5f16b97c4f5af30dc93d8a11d9dd8cec709df9dc4ed09929da38907f1bfc6fd038689e18302d0bfecff01ea85edb556000601e901a6afb323bb88e912adafeb09cecff50588b88f02cfcffd0181d8836b9bdd22fed121c49314ff9709c5b905e4c303979330000601e901951ced220bd106001a01e9010509bc016f0603181701230d0e0702011305021201010201140000001a031917190612220d01130401010e27000b069601d529b109861db1c1e5d6e111d0f4a3b4870881ef84bac905f0a6e191ad02d5faac93c301cd969abef56bbcb2b9ab30ecf482e51da7df9ba309e2cab3e10995afd4ed07f49ad6b103878ff1cf02d1b3c7bb01ead6aac956000601b901bdc1bf23c7a1cd12b3d7d709d1f789058a978b02d0c3b1018284cf6b9bdd238ad521c4931586b309c8dd05e4c303989f30000601b901a91ced220bd506001a01b901d501000507d3010bdb29b709861dc0d0dc878f11d9fd9dd1890885fedef6a705f3a9df9b8302d7aa9fd28d01cdffdfe4bb6bf3d6dfa5318684c2cb1db6e98ead09e7cdda8f099a8b9fc307f8a3adbf0388d98ac102d2e18f9501ebcf86a757000501bc0143e09cd123d9c6e312bd93b909d6f1e7058ce5c502d1f0bf0182c7c16b9bdd239cdb21c49315919d09cdd305e4c30399f131000501bc013ac71ced220bdb07001a01bc01c50101000012a902000be729c309861ddeeec8e7eb11ec8f928b8d088e9e93ede305f9afdbaeaf02da8a86cfa101cfd2eaafc76ce29fab9931b8a5c2971dd4fcf4c109f1d4a6eb09a3c2b4ef0880b4dbdb038bebbca502d5bc9ec901edc0bde360000601bc01a5d2f523fe918f12d08afd09e0e7a3059282b902d4cadb0183cda56b9bdd23c0e721c49315a6f109d7bf05e4c3039d9530000601bc01831ced220be706001a01bc01a801020000128d02000bf329cf09861dfd8cb5c8c711fea186c5910896bdc8e59f05ffb5d7c1db02dce9edccb501d1a5f4fad36dd0e7f78d31eac6c1e31df390dad509fbdaf3c709acf9ca9b0888c689f7038efdee8902d897adfd01efb1f59f60000501e50144eb899924a2dbbb12e382c109eadcdf05979fad02d7a4f70184d3896baed923e4f321c49315bcc509e1ab05e4c303a0b931000601e501bf1ced220bf306001901e501128c010200000c02012e74100c060212180d0a020e0000001a01041409080d021306170a2a1005011029000a02fd010bfb29d709861e91a0a8deaf128aacfeebe9089bfd96dfc70683b9d4f9a302ded4b29fed01d2b2d1acdb6e9ac2ff85328c8796eb1e879df48d0a82b4d1af09b39eade3088dfca8df03918a8fa102d9fee2f501f0d2efc757000601bd0199adb124bb8d8312efd29909f1ab87059adda502d98bdf0185aca17383f523fcfb21c49315cafd27000701bd01a2d102000501bd013be71ced220bfb07001a01bd01f90101000001070081000c8729e309861eafbe95bf8b129cbef3a5ed08a49ccbd7830689bfd18ccf02e1b4999d8101d485dbf7e76f898bcaf932bea896b71ea5b1daa10a8cbb9e8b09bcd5c38f08968dd6fb03949cc18502dcd9f2a901f2c4a783018a9adef145dee3d524dfd7af1382c9dd09fba0c3059ffa9902dbe5fb0186b28573f7a924a18721c49315e0d10cb2eb05e4c303a5f501c9fb69e53ca31ced220c870b9309cf0983038101e701a5694d372321150f0b070503011311df010101c0002d0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1427,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 189 0xfdb0200052001d50215030301180b090418070a0707030e250b01121500051e01d30100051e01c5020b0c0118090f081810181403010d0a021200063601b50100050601b30100050601a501000506019b010005060195020100000f8d02180e040618160211370304040604030110050200000f851f00050601f10100050601e90100050601e50100052001e302180b0104120218181203330401070502020412050200000ed51b00050601cb020100000ebf02010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1427,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block4 (.nil))
      36 273 0x11cd0208063101840c18090c030412030c0511cb0203000011c1021e03010101210f0c232e021402040e0511bf02061218040e0630240b010d0209010e0504000011af02321c330318160f0505020a4f00051a01a7021a110717012b020101012d020e0503020101140005610111990201000011910800050601f70100050601ef0100050601e30100051d01e102110701010a0422181519280b0c0510df1200054b01d90100050601cf0100050601cb0100052001c1020e060616021818110704081d040303100204121500053101b102010000109102090803030a0e01181305481404010e05108f0203000010870202020c3c700540010b010a050200001081020100000fff02013a00450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1427,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block5 (.nil))
      35 196 0x14830200051f01f102150631180b0109141117080601010e0513ef0203000013d91a00050601cb0100050601c70100050601b50201000013930202040604083c2b05250a01010c1500052a01f70100050601f10100050601e70100053401e3021306181724060e0e1a010a0307020102101300051601d7022319111607020b0a15061805130f0006280112c90200050601ab02010000128f0700051c01fd02110712062010071007290e0902010e0502000011e10201000011d502011f00450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1427,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 247 0xfdd02130107070a18181503101f011102020410050fdb1700055501d702161c1019070d04040313051803060e021200066e01d30100053d01c702090802070808081808080816011207210f01121500054e01b702580818181102020101010d0605180c0a010212050fb5020300000fb31e00050601a701000506019d010005060195020100000f8d02063101890201041804040f0a070106010110050200000f872000050601f10100050601eb0100050601e50100053301e30211040f470a031816010a070302040e050200000ed7021102040104141606250229250c050ed5020300000ecb020100000ebf02013600430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1427,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block7 (.nil))
      36 318 0x11cd020b0e03082818040c07151c020c0b0e0511cb0203000011c10207072f1d1102370a010103040c0511bf021a0243050a071f180207080601010e0504000011b1020c020704020130153311050209070702105400051c01a902120706010a0c02281b0203180f09090404040301140502000011990201000011912300050601f70100050601ef0100050601e50100053a01e102011d0717014847011813050205070902100510df1600051901db021b0a0e0a7609070e0a16100802010e0510d91400055001cf0100050601cd0100052b01c30222053701310f0802080510c1020e07230c1d1503100817010902060701100504000010b102010000109102130401170113040c041f011921100e05108f020300001089020a010a04282e02162307010403010e050200001083020100000fff02016300450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1427,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block8 (.nil))
      35 280 0x14850200051f01f10209310106270209101005030214030e0513ef0203000013d91a00050601cd0100050601c70100050601b50201000013930210100a441c1107020701070601011600064e01f9021818231407030303212701010c0512f71200051b01f302410401193e040202020f020107280801100512f11600055501e90100053401e3021a0d220910130517011802070d030e1100051801d9020809040101011236112c0704090807011200053f0112c90201000012ad0208180808181817310d03010401010101100512ab02030000128f0201000011fd020b0a031817012d0315100904070c0202100502000011e302150510061c0c0c0b0604031818061201100511e10203000011d502015e00450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1423,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2119 0x1f0914300a050401010d250b020b0e000608d001110f03150418090f172c0202010c040305011213000b08ba01b92b91098614a2a39198cf099b9bcdd18106e0e185ddc503898999f0ab01ebebf5f6cd7bc4dc9fd33893ccebbd21d8c7da8b0b9dc2c8d90ac4e2c585098ee4c4c503c1cbc1d70384f6ec9701e9addac17acee3af54000501b201addba503000901b20186c3f303000601b201bcd756e3ed28b8b918a1ef0b000701b201d6cb02000b01b201b901001a01b201bb01000505b301b902000dbb2b93098614a5a584b5dd099ccb82819306e1e1d6e79f0389c3d680b101ec8f80b3b77bd78cb3a9389bfa808721ddc999d10b9f98b39b0ac6ab95df0990928c9f03c28eb1f50385b0d9b501e9d0b5d37ae181fd40a8c4ed23b2fcbf6000080fe0010587a48904000501af0195d2f556e3ed28bebb18a5bd0c000701af01d79102000b01af01bb01001a01af01b801000608a601c52b9d098614b4aec4c7a309a3b887f1ed06e6e4ec97e1038be882d0cf01edbeb4e3c97cb2fd95d738c5dbe6f921f6d0d7af0ba7c5c7e50ace96a9a10996f5f2e103c4dce38b0387d1fbcb01eafdfdad7bbc9b8340d6b2dd23cda2c111d1dfa560000d01a90196c28b56e3ed28dcc518b7c30c000701a901d9ef02000901a901200dc503001a01a901ab01000601a901cd2ba5098609a8f5d9b2b506eae7b0bec9038dd1f390e701eecaded6f17cfcbde4af38e790b9a1228ad6d5c70bae9cf1ed0ad4b8ec89099cac91c903c6e8a4830389b9b0c301ec88e9f57c8595bb40fccea523e2a7a911dc95ad5a000e01a9019b8356e3ed28f4cd18c5fb0b000701a901dc8702000b01a901cd01001a01a901a10100050d88010dd32bab098609ad83f6c2eb06ede9a3dbd7038f81a7c0f901efb3fe8daf7db3ce9fb1398097f6ff2299db94990bb39eb1b30ad992de9709a0b4e8d703c8b0f4dd038ae6f89d01ecf0fbab7cbbf1a54199a2fb23f28af711e3fdf35b000d01ac0197dddd56e3ed2986d318d0e50c000701ac01ddd902000b01ac01d301001a01ac0199010100000f9302000dd92bb1098609b19293d3a106f0eb96f8e50390b0dbf18b01f09d9dc3ed7deadedab339999fb4dd22a8dfd2eb0bb89ff0f90addecd0a509a4bdbfe503c9f9c5b7038c94bff701edd98ce17cf2cd8f41b5f7d12481eec511ebe6b964000e01d101a0b756e3ed2998d918dbcf0b000701d101dfab02000901d1011f0dd903001a01d101920102000004042707080b7a01021b160e0c010e000000050a300e0a172a01010407060a0101011028000a0b9c010ddf2bb7098609b5a0b0e3d706f3ed8a95f30391e090a19d01f186bcfaab7ea1ef95b539b2a6f2bb22b7e491bd0bbda1b0bf0ae2c6c2b337000601a801cbc296910293daf308000608e20141d2cca72491d29311f3ceff0c000d01a80198e39156e3ed29aadf18e6b90c000701a801e0fd02000b01a801df01001901a8010f8b02000502c701f702000df12bc9098609c1cb8894f906fcf2e3ed9d0395eeadb1d301f3c29b9de57fc7a0c6bb39fdbdabd522e4f1cdb30bcca5ef910af0d498dd3a0006019f01d09c889f01f0f9d2b9090006019f01a8caa924c0fcfd128b88d10b000e019f01ab9f56e3ed29e0f11986f70b0007058501e501000a06a6011e0df103001a019f01f601000503e5010df72bcf098606fff4d78aab03979de1e1e501f4abbad4a37ffeb181bd3a96c4e9b322f3f68c850bd1a7aed70af5ae8aeb31000601a301d1e4d8f901f1e1e3ef09000601a301c59eff24d0e0cb1292f1970b000d01a3019aedf956e3ed29f2f71991e10c000701a301e7c502000b01a301f701001a01a301ef010100000eeb02000dfb2bd309860781f5f99ddf039892da81f101f4f1cfcdf70180a391a8e93aa79f92c722fdf98b910bd4d383db0af8bfac9f3b000601a301d2eab9b501f2a79a9309000601a301d8ace322cedf9512988c9b0b000e01a3019ab556e3ed29fefb1998fd0b000701a301e8d102000b01a301fb01001a01a301ea010200000ee902000dfd2bd509860782f6caa7b90398cd9691f701f594da8ae10180b5c1bcbf3aafcca7912382facad70bd6a8ee9d0afa87fcf93b000601a001d3ada9d301f2c9f5a509000501a00142e1f3d522d3d9f3129ad9dd0c000d01a0019bb0d356e3ed2a84fd199ccb0eaaab06d88303e99715000a01a0010dfd02001a01a001e801000602c101892be109860788fab0e1d5039babfef29b01f6e798f7dd0181a3e2b2c33ae1dba2cd23a183c7fb0be0abeda90b83bbe19531000601a101d6becb8701f49a989109000601a1019b9d8122f1baa712aaaae90b000d01a1019cb68756e3ed2aa98919b29f0c000701a101d0a902000901a1011d0e8903001a01a101db01010000010700810ed102000e932beb0986039dd0abc2b901f896cda7ef0181ffd394f13b8bbd89bf23ba8b85d90be8d981f30b8ba6f4d7390006019401d98cfc9d01f5c7dfeb09000501940143caffbb238a9ffd12b7aeb30c000d0194019da59d56e3ed2ac79319c4a50c0007019401d2f30200090194011c0e9303001a019401d001020000000e9f2bf7098601f9e98c94eb0182edf48af53bbdcc84fb23d89482fd0bf2dc80ff0b94dad8f32c0006018e01dc9e9dd101f79882d7090006018e0184a8e723a880b1070011018e019eaad156e3ed2aeb9f19d9f90c0007018e01d5ff020009018e011b0e9f03001a018e01c3010005018e010ea72bff09860183b7b4d9cd3bdf80d7a323ec9a81950bf9b3ab870b9afd9bdb07c4e088e303dea9dec901f8a2ef9f0189e993c544aac4af23bbeba911c59eb5099889eb0496caa502c0dfe3019f83c956e3ed2b83a719e8b10cb2eb06d88303d88701e9bb7aa543a921ad1a0ea70b8f09cf0983038101e701a5694d372321150f0b07050301130ebb0101018b00390101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1423,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block10 (.nil))
      28 2481 0x10eb02000cc72a9f09861fc5b0da86a712f6b6e99db108cd8da498ff06a7bcf8b4bb02ef84b6ddd501dc9ca0ebb373ada3bead34b7bed6c31fbaf2b3f50abea691a709ebb6ccfb08c1bfcdbb03a3e7c4a902eb9599e901fbf1a8ff5b000601bd01d185952695869b13e7c79d0ab0938305b9eecd02ea9cbb018bc9a971a4d525e1c721000701bd01a69f02000501bd01a701000b01bd01c701001a01bd01ea010203000809fe01c92aa109861fcab3efb6e912f9b8dcbabf08cebcd8c99106a8bdc9be9502efbef2eddb01dcbfaba89d73bfd3d28334bfebeb8d1fbff3f3bb0abffbfbe909ecff9dd508c2ed959503a4aab4c702ebcf878701fc99b99156000601bc01dcce9b269b90b513eadb930ab1e6cd05badde302ead695018bdfc771b6db25e7c921000701bc01a7f105e4c3039ee908000b01bc01c901001a01bc01e70101000010e102000ccd2aa509861fd4ba9a97ed12ffbcc2f4db08d19bc1a9b506aabeebd1c902f0b3eb8de701dd85c0a1f173e4b3f9af34d0c694a11fc9f6f2c70ac3a7d0ed09f090bf8908c5c8a4c903a5b0958302ecc2e1c301fce9d9b560000501b40148f3e0a726a7a4e913f182ff0ab58de105bcbc8f02ebc9c9018c8c8371dae725f3cd22000701b401ab9505e4c3039fed08000901b401220ccd03001a01b401e001000602ef01d32aab09861fe3c3daa9b31388c29ccc8508d5a9deb9eb06adc0deeed702f1e39fbdf901ddeedfd8af749bc4b4b134e9cdd1ff1fd8fbb1990ac8a990b309f4eab19742000601bb01a6f8e5dd01fde289eb09000601bb0196bbb926b9c3b713fabee10aba88bf05bf89d102ecf6d7018ccedd7290f92685d321000701bb01b08b02000501bb01b301000b01bb01d301001a01bb01d501000805d10110d302000cd52aad09861fe8c6efd9f5138bc48fe99308d6d992e9fd06aec1aff8b102f29ddbcdff01de91ea959974adf4c88734f1fae6c91fddfcf0df0ac9fefaf509f6b381f147000602e801a7bbd5fb01fe8a99fd0189e993c549a284bf26bfcdd113fdd2d70abbdc8905bff8e702edb0b1018ce4fb72a2ff268bd521b88f1488890ab1dd05e4c303a1f501c9fb69e537cb1ced210cd54b001a01b401d201020000000cdb2ab309861ff7d0afebbb1394c9e9c0bd08dae7affab306b1c3a395bf02f3cd8ffe9101defb89cbd774e5858389358b82a4a71fed81afb10acf80babb09fb8cf3ff08cf879abf03a984a6d553000601b401b69490c904000901b40197c0f903000501b401d7da9303a7f6ff018da7d57a9f9556e3ed269ddb16f89d17000701b401bcf102000601b401c721ad210cdb06001a01b401c701000601b401e52abd09862090e09ade8513a3d3a9d28308e1d4b5eb8d06b6c6b8c68102f5f1bcceaf01e0aabdfbe975c0f5e5b735b4e48b99208688ed8f0ad7adcf850a82f887c142000601ae01abd2d7eb04000601ae019ec692b704000901ae01a9dfc703000501ae01dcfbad03aac4c1018e96eb7affab56e3ed26bbe5178aa317000701ae01bfcf02000501ae013ff921ad210ce507001a01ae01b701000502e0010cf92ad1098613c1e6a9f58f08efaec1ccc106c0cce3a78502faba95eeeb01e389a6dc8d76f8d7aa933688a7d8fd20b897e8cb0ae887f8990a92ceaec53d000601b201b0efba9704000601b201a0be8b9304000901b201ce9ce303000501b201e7bde103afdfc5018ff5977cbfd756e3ed26f7f917aeaf17000701b201c58b02000601b201dd21ad200cf906001a01b201970101000001070081000cff2ad7098613caec83ccb908f3bcdedcf706c3ced6c49302fbe9ca9efd01e3f2c692cb77afe7e59536a1af96db20c79ca79d0aed89b7df0a97a8a0d347000601ae01b2b88af104000701ae0188bc9503000901ae01d995c503000501ae01ead1d703b1a7d30190b7f17cf9b156e3ed2789ff17b99917000701ae01c6dd02000501ae0140fb21ad200cff07001a01ae018d01000606ab01832adb098613d0efea86d508f69bc7bd9b06c5cff8d7c702fcdec2bf8901e4b8db8c9f77d4c88cc136b289bfef20d19fa6a90af0b58ce30a9ab9c28707c4e088e303b3bdebad02c1cad8a101a1ba87c157da98892df8b19717e0bbb10cc3deef06ecdefb03b2ad870190e4ad7d9fed56e3ed27968317c0b578000701c601c7e902000601c6018f21ad200d8306001a01c601870101000018100305182704050c2409100c12000701dd01108502000d852add098613d3f1dda3e308f7cafbedad06c6d0c9e1a102fd98fecf8f01e4dbe5c98977e6f8a09736bab6d4b920d6a0e5ef0af28af7a50a9c8292e108ebc3fca103b480dbcb02f996d48b01e2a798ed76f4c7c359000501dc01a4fc8103000901dc01f2ffb703000501dc0190facb56e3ed279c8517c4830c000701dc01c8af02000501dc01419921ad200d8507001901dc0110840102000003010301b30804010501290102080c0216000501db01011d161a100305100614060a020d0e000c01db019d2af5098613f888c4818b098883f0af8506d2d896d5d90382d6d08fd701e880e3a38179c3ba8c9f379ed4cbb12192b2e0b70b8690f5bd0aaee9db9908fbe6d8d903baa39eb302feccf2f301e5c7dec578cfb6eb54000501db01e48ab903000901db01fc81bf03000601db0185b356e3ed27e49d17efab0b000701db01cef702000601db019121ad200d9d06001a01db01e101010000230d1818180f080118150a030b02010110000000060f0102050a0917045f130201010e28000a0494010da12af9098613fe8caabba7098ae2d98fa906d4d9b8e98d0383cbc8afe301e8c6f89cd579e89ab3cb37afaef4c5219cb5dfc30b89bccac10ab1fafccd08fec1e88d03bba8feef02ffc0cdaf01e68d94e978f3f48755000501af01eecced03000901af01fdc1eb03000601af01b1ef56e3ed27f0a117f6c70b000801af018301000601af01a521ad200da106001a01af01db01000601af01a32afb098614818e9dd8b5098c928dbfbb06d5da89f2e703848684bfe901e8ea82d9bf79facac7a137b7dc898f21a1b79f890b8b92b5830ab3c3cda708ffefafe703bbebef8d02fffabacd01e6afeffb798692d540a8c4ed22f3ee875c000801af0104fea28104000501af0193c88d56e3ed27f6a317fa950c000701af01d0c902000501af0142af21ad200da307001a01af01d901000501af010dad2b850986149097dde9fb0992ff93b09506dadd9fa3a90386aab1908701ea99b789d17ad6bba9cf37e1bdf08121babedce70b93bfc9cd0abbaee0e90986d396a903bebaa0a303829bdce301e7ddb7d579e1abdb40a8c4ed238e948911c59eb5099889eb058282ef02c0dfe30194b7a356e3ed2894ad188c9b0cb2eb06d88303d3a701e9bb7aa543a921ad200dad0b8f09cf0983038101e701a5694d372321150f0b07050301130fcb010101ac00350101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1423,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block11 (.nil))
      28 2307 0x1070081000be729bf09861dd498d7edc711e5dbcea891088ba9d2929f05f79ec4e2db02d98df0dbb501cf88aa83d36cbb9c8e8d31a6c6fae31dcaaac9d509ee8e98c709a098ab9b0880b4dbdb038addb98902d5bc9ec901eceba29f5c000601bc01a5d2f523f19cbb12d08afd09e0e7a3059096ad02d4cadb01839e896af5a123c0e721b88f15a6f109d7bf05e4c3039d9530000601bc01831ced220be706001a01bc01b301010000129702000bf329cb09861df2abd890d311f7e781d6e50893c68cb38b05fda2ab9cf702dbecd9bbd901d0dae8f0cf6da9bd849131d8d5f69f1de8b3c6f909f89197d309a9cc8fb70888c689f7038deedabd02d897adfd01eedc838b60000501d40144eb89992495d9d712e382c109eadcdf0595b1b102d7a4f70184a3bd6baed923e4f321b88f15bcc509e1ab05e4c303a0b931000601d401bf1ced220bf306001a01d40196010200001807053008140d0718160211040201011016000701e401128502000bfb29d309861e86b8add2db1283eececb9d089983ddf3d30681a4efc3df02ddd6c9fbf101d1e792e3f76df2fdd2e931fa8ac8c71dfcb9c59109fee8c1db09afeed29f088dfca8df038ffa9bb502d9fee2f501effcc3d35b000601e30199adb124ae82bf12efd29909f1ab870598ee8902d98bdf0184fcb57383f523fcfb21b88f15cafd27000701e301a2d102000501e3013be71ced220bfb07001901e30112840102000012181b09181302300307050205020202100000000a0a2d201701050c1f1206010c27000b099e018729df09861ea4cbadf5e71295fa81f9f108a1a09894bf0687a8d5fdfb02e0b5b2dc9501d3b9d1d0f36ee19ec8ed32ac99c4831e9ac2c2b50a88ebc0e709b9a2b6bb08968dd6fb03938bbce902dcd9f2a901f1eda4bf56000501d20145dee3d524d2bfdb1382c9dd09fba0c3059e898d02dbe5fb018681e973f7a924a18721b88f15e0d128000701d201a5f502000601d201a31ced220c8706001a01d201e9010100000205041b021877180613240803020e14000707cd0111dd02000c8d29e509861eb3d4ee87ad129effdbd19b08a5aeb5a4f5068aaac99b8902e1e4e78ca701d4a2f187b16f98af83ef32c5a181e11ea9c781870a8ded80ad09bdfca8c9089a96ae890394d48dc302de87ba8301f2e5d4f55b000601bc0181bee724e4dea9138c85bf0a809ba105a0d6cf02dd93890186c4c374b18324b38d21b88f15ebbb0cb2eb05e4c303a7c73000050abe013cc11ced220c8d07001a01bc01dc0102000011d502000c9129e909861ebddb98e8b112a583c28bb708a88d9e8599068cabebaebd02e2d9dfacb301d4e98681856fbd8fab9b32d5fbaaf51eb3ca80930a9198d5b109c18dc9fd089cf1bdbd0395d9edff02defb94bf01f3b5f59960000601b90198d0f324f0f2dd1392adab0a83c2b505a2b4fb02de86bd0186f0ff74d7bf24bf9121b88f15f2d727000701b901a8d302000601b901d51ced220c9106001a01b901d401020000000c9729ef09861ecce4d8f9f712ae899be2e108ac9bbb95cf068faddecbcb02e48993dcc501d5d2a5b7c36ff49fe69d32ef82e8d31ec2cebee50a969a94f709c5e7bc8b08a0fa94cb0397a2bed902e0a8dc9901f4aea5cf5d000601b901bbac85258391ab139be98d0a88bd9305a582bd02dfb3cb0187b3d975919924d19721b88f15fdc127000701b901aaa502000501b9013cf31ced220c9707001a01b901c701000601b9019f29f709861ee0f1aebbff12ba90e8d79908b1d98cd6970693b0a2f2b302e5f3849cdd01d6decfaaeb70bde0b4f53390b7bafb1ed6d4bcfd0a9cf1beff09cc89fef308a6b0b3b30399adffd102e290919101f5cee69756000501b90146e9d09d259bba9313a8b8e50a8f8bbb05a8bf9502e19ab301888cd175de9124e99f21b88f168bf928000701b901acbd02000601b9019b1ced220c9f06001a01b901b7010006039e01a329fb09861eeaf7d99d8312c094cf91b508b4b7f5b6bb0695b1c585e702e6e7fcbce901d7a4e4a4bf70e2c0dca133a191e48f1ee0d7bc890aa09d948309cf9ba0a708a98bc2e7039ab3e08d02e383ebcd01f69f86bb56000601e50180e2a925a7cec713aee0d10a92b2cf05aa9dc102e28de70188b98d7684cd24f5a321b88f16939527000701e501adc902000601e501af1ced220ca306001a01e501af010100000e2007040201062e041101010c0000000b1201300c0c0c08010201180612050e05011228000a05eb010cab2a8309861eff84aedf8b12cc9c9c85ed08b9f5c6f7830699b489accf02e8d1ecfd8101d8b18e97e771ac81aaf933c2c6b6b71ef4ddbaa10aa6f4be8b09d5bde38f08aec1e1cf039cbfa18502e4eba0c501f7bfc78357000601b901af86c125bff7af13bbb0a90a9980f705adda9902e3f4cf0189928576d1c5258dab21b88f16a1cd27000701b901afe102000601b901d71ced220cab06001a01b9019f01000601b901af2a8709861f898ad9c08f12d2a082c08908bcd4afd7a7069bb5abc08302e9c6e59d8d01d8f7a391bb71d0e1d2a533d3a0dfcb1efee0b9ad0aaaa0938f09d8cf84c308b19cf183039dc581c102e5defb8101f88fe7a756000501b90147c698cd25cc8be313c1d8950a9ca88b05afb8c502e4e8830189bec176f8812599af21b88f16a8e90cb2eb06d88303b0ed01e9bb7aa53deb1ced220caf3d001901b901119702000601b901bd2a9509861faca0ef93dd12e7ada98beb08c6a09ea8a506a2b9e383f902ece08a8db701daececbba172d1b2dbff348ddcefd11fa1eaf6970ab5f8fcdd09e3cbb9b908badbe6f903a199939302e8f3f7d301faa8d8a556000601b9019797f725f6d39913d7e3cf0aa7f19105b5c2df02e7fbf9018ada9370cab725c3bd21b88f16c28b0a9e8505e4c3039bdd30000b01b901bd01001a01b901fd01000501b9010cc12a9909861fb6a799f4e112edb18fc68708c8ff8788c906a4bb8597ad02edd582adc301dbb381b4f572f69383ab349eb798e51fabedf5a30ab9a4d1e109e6dcdaed08bdb6f6ad03a29ef3cf02e9e7d28f01faf8f8c90189e993c548aeaa832682e7cd13de8bbb0aab98a505b7a18b02e8efad018b86cf70eec325cfc121b88f16c9a70aa1a905e4c3039ce101c9fb69e537cb1ced220cc10b8f09cf0983038101e701a5694d372321150f0b070503011310f5010101b600350101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1423,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block12 (.nil))
      26 2540 0x149b02000b9528ed09861c8696eba8b510ea8dd9fed30c82d2f791a907d391eedcbd05ce84c8d4f102c6b0cfc9bf01c3e9fcc5d966c9e5e7c72ed08baf891bfced9c9f09a9cf89b508dff6beb107c8e8dff102f5a7bfbb02c2f89ffb01dffe8cbd65e7eeb340cb9fff21f7fa9111ceda97099d84c904ecc8a702c28cf17c8ebb6baefb21ca9521b88f1492f309949d05e4c30386df0195000601bd01e91ced230b9506001a01bd019a01000514aa010b9928f109861c909d9689b910f091c0b8ef0c86fa9bdfbd07d5f0d7bce105d085eae8a502c7a5c7e9cb01c4b091bfad66eec68ef32ee0e5d89d1c86f09bab09acfadeb908e387dfe507cbc3efa502f6ad9ff702c3ebfab701e0ceace1668cabcf40e2b28b22848ec511d5828309a0abdd04eea6d302c380a57cbaf76bd5b721d69921b88f149a8f0997c105e4c30387eb0191000501c40137fd1ced230b9907001901c401148d010100000107008113fb02000b9f28f709861c9fa6d69aff10f9979a90990c8db592d4db07d9fef4cd9705d387de85b302c8d4fc99dd01c599b0f5eb67a5d6c9f52ef9ed95fb1c95f4d9fd09b1fc9dff08e7e1d1f307cfccc6b302f7f5f0d102c599c29101e1c6dd9766c387b941858d9d2296ad9311debde509a5a6bb04f0f49502c4adb37cfdd16c8f9121e89f21b88f14a4f9099cb705e4c30389bd019f000601d9019b1ced230b9f06001a01d901050afc0116040702010a26090f13042c050c0902010112000c06a101a728ff09861cb3b3abdd8711859ee784d10c9683dbf18307dfbcc68ddf05d78aa2ac9b02cabeecd9f501c6a5dae99367ef9798cd2f9ba1e8a31ca9fad89509b8d3c88708ee8494db07d582e59b02fa81b1c902c780f78901e2e79ddf678c81f141b3b1b522aed5fb11eb8dbd09abf4e304f4b0ed02c6949b7dd6c96cdc892280a721b88f14b3b109a2ff05e4c3038bd50190000601bd01c31ced230ba706001a01bd01e101000601bd01ab298309861cbdb9d6be8b118ba2cdbeed0c9aab80bf9707e29baeee8305d98bc4bfcf02cbb3e4fa8101c6ebefe2e76893f7bff92fabfc91b71cb3fdd7a109bbff9d8b08f195b68f07d7ddf4cf02fb87928502c7f4d1c501e3b7be8367b0bf8d41cac3c122baeaaf11f1b5a909af9bf704f68f9902c787cf7e83856d82c5228cab21b88f14bacd09a6a305e4c3038ce10190000601bd01d71ced230bab06001a01bd01d501000601bd01ad298509861cc2bcebeecd118ea4c0dbfb0c9cbed2e6a107e3cae39e9505da8c95c9a902cbeea18a8701c78efa9fd168a6a7d3cf2fb4a9a6811cb8ff96e709bdd587cd08f2de86e907d98bbca902fbca82a302c8aebee301e3dfce9567c2dddb41d68cc722c0f4c911f4c99f09b0efc104f6feaf02c7c1a97e99a36d95e32292ad21b88f14be9b09a7f505e4c3038da70190000601be01e11ced230bad06001a01be01cf01000603a801b3298b09861cd1c6ac80931197aa9ab3a50ca2f9c9dbbf07e7d980aecb05dd8e88e6b702cd9dd5ba9901c7f899d68f68ddb88ed12fcdb0e3df1cc883d5b909c2d6c79308f7b7f8f707dd9493b702fd92d2fd02c9dc86bd01e4d7fecb5c000501ea0141f8e7d922d3939711fe858109b5ea9f04f9cbf102c8eeb77edbfd6dcfbd22a4b321b88f14c98509aceb05e4c3038ef930000501ea0138ff1ced230bb307001a01ea01bd01000506c4012021040211200d090101010c0000000303010202010e1f01020a6e3018031101041222000b04d901bf299709861cefd9aca39f11a9b5cde1f90cafefb7c5fb07eff5bacfb705e391efa0d302cffcbe9abd01c9cad8c38b69cbd984d52fffbfdf9b1ce68cd2dd09ccd9c69f0980ebdd9307e5a5c1d30380a3f4b102ccb795f101e6c8dfb75c000601be01be9dfd22f7d0b31290fcc509bfdfdb04fee6f502cbc8d37fe1b16af5a122c8bf21b88f14ded909b6d705e4c303929d2f000601bf01bb1ced230bbf06001901bf01139b01010000000bc929a109861d88e99795e911b8bf8df3bf0cbad1d389ad07f6e2c0c09105e89584d19502d2a0eaeadb01cafa8cf39d6aa7c9e78330a9a1c68d1cff9490bb09d586dae90988d6f0d507ec89a8950382f2a5c702ced8b88701e891b09164000501c20142f88b9b239683b512a0e09309c881cd058392e302cde9950180d0c76af5a122e6c921b88f14f0df09bef105e4c30394fb31000601c201ed1ced230bc906001a01c201ff0101000012fb02000bcb29a309861d8decacc6ab11bbc18190cd0cbce5a5b0b707f891f4f0a305e995d5daef02d2dba6fae101cb9d97b0876ab9f9fad930b1cedad71d8495d08109d6dcc5ab098a9fc1af07edb6efef0383b595e502cf92a5a501e8b9c0a366000601d90183d4a1239c8dcf12a3f48909c9d597058481f902cea2ef0180e6e56af5a122eccb21b88f14f4ad09c0c305e4c30395c130000501d90139f71ced230bcb07001a01d901fa0102000007040419461401400d16022a1e08030e1016000a069a010bcf29a709861d97f2d7a7af11c1c4e7cae90cc18cc9fecb07faf0ddd0c705eb96f7eea302d3d09f9aed01cbe3aca9db6adedaa28530c2a983eb1d8e98cf8d09da889aaf098db0e2e307f091ffa30384baf6a102d085ffe101e989e0c75d000601dc019ae6ad23a8a28312aa9bf509ccfcab0585e0a502cf96a3018193a16af5a122f8cf21b88f14fbc909c3e705e4c30396cd30000601dc018b1ced230bcf06001a01dc01ef010100000a0c0601010c240e21011818020a090101021218000704bf0112eb02000bd129a909861d9cf5ecd7f111c4c6dae7f70cc3a09ca5d507fca09280d905ec97c8f7fd02d48adbaaf301cc86b6e6c56af18ab5db30cad698b51d939a8ed309dbde84f1098ef9b3bd07f1bfc6fd0384fde6bf02d0bfecff01e9b1f0d961000601bc01a6afb323aeac9d12adafeb09cecff50586cfbb02cfcffd0181a9bf6af5a122fed121b88f14ff9709c5b905e4c303979330000601bc01951ced230bd106001a01bc01ea01000501bc01e102000bd529ad09861da6fc97b8f511cacac1a29307fefefae0fd05ee98eb8bb102d4ffd3caff01cccccbe0996b95eadd8730dbb0c1c91d9d9d8ddf09df89d9f509928ad4f107f49ad6b1038683c6fb02d1b3c7bb01ea8290fd5a000601bc01bdc1bf23bac0d112b3d7d709d1f7890588ade702d0c3b10181d5fb6af5a1238ad521b88f1586b309c8dd05e4c303989f30000601bc01a91ced220bd506001a01bc01e00102000012d102000bdb29b309861db685d7cabb11d3d09af9bd08838d97f1b305f19adea8bf02d6af87fb9101cdb5eb96d76bccfb988930f4b7ffa71daca1ccb109e48b99bb0996e4c6ff07f8a3adbf0387cc97d502d2e18f9501eafac1b30189e993c543e09cd123ccdf9f12bd93b909d6f1e7058afba902d1f0bf018298d56af5a1239cdb21b88f15919d09cdd305e4c30399f101c9fb69e53ac71ced220bdb0b8f09cf0983038101e701a5694d372321150f0b070503011312d0010201bf00310101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1423,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 187 0xfdd02043306120b010505011801180d060501101400052601db0100050601cd0100052001bd02171d1c14090801040101170111010504150112050200000fbb1b00050601ad0100050601a301000506019b010005060195020100000f8d020f2523010414040e0a11070315010e050200000ef71d00050601f10100050601ed0100050601eb0100050601dd0100051f01d30217010b21220d02020114201102020e050ed1020300000ec5020100000ebd02012200430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1423,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block14 (.nil))
      36 188 0x11c90200050601b90100050601b10201000011a1020444018a1816020507070401010c05020000111b00064f01ff0100050601f70100050601ed0100050601e90100050601e30100050601d70100051f01d5021305040e0406302c04180e0307010e0510d30203000010cb1a00050601b901000506019901000506018f0100050601890201000010870209080402012c0e0d140c29190c051085020300000fe302041911050211065f13071813120802021005023200450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1423,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block15 (.nil))
      35 254 0x13fd0200052101e5020b0d02181807030e060c050117011819100513e30203000013d91c00050601d30100050601c102010000139f020c0d1b3903050711070a0219140007018d0113830200050601fd0100053c01f302080d01060c061d191701073409020102100512f11600051b01ed020b06010e1f03090f5e1702181b140201100512eb0203000012e31c00050601d30100050601b501000506019902010000128702670a040336120a02091b2004071500052701120512850400053301ed020a020f08110c2103171504250b010e0502000011df0206020101010118111804631106012e040a0d120511dd0203000011d702013600450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1423,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 189 0xfdf021c140f021e1206010306070305010e1200052801db0100050601cd0100052201bd020e0701020e010802180612151b18090c0101010114050200000fbb1d00050601af0100050601a301000506019d010005060195020100000f8d0231060810140101011911050b0803040110050200000ef91f00050601f10100050601ed0100050601eb0100050601dd0100051f01d30209010402190c10082119130718010e050ed1020300000ec5020100000ebd02012200430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1423,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block17 (.nil))
      36 232 0x11cb0200050601bb0100050601b30100051c01a302330414040b0602102509090303010e05020000119b0201000011811d00050601f90100050601ed0100051f01eb0202130a0418602e022d030d0504030e0510e91400052901e30100050601d90100052301d502080e06120618181007010623090c02060102120510d31800052b01cb0100050601bb0100050601990100051f01910212020510171912070601082818010e05108f02030000108b02010000108702230602020112080716060a040c051085020300000fe5020f060417041c0c080f062c07090507041005024b00450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1423,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block18 (.nil))
      35 278 0x13ff020f10161a01061240081602010c0513fd1300051701e5020f021c2c0f0810071c0e08010c0513e30203000013d91800050601d30100050601c102010000139f0210024f350407010803040a0502000013831900050601ff0100053901f3020903071001181002019618050309080e0512f11500051901ef020f170a081e0a1708010c0c210f010e0512eb1400052901e50100050601d50100052301b7020a0101050118084018070f020a0a02010101120512b502030000129b02010000128702125c071b0417060c010303010c0512853500053301ed02180f091822070402191602020502060203020102140502000011df021810071129170821010407040c0511dd0203000011d702013600450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1409,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2544 0xff902000da12aeb098613e4f6f297e908ffaab3f3c706cca7d0dda302ffe3bbfbed01e6a28ab0db78cee6fb8536e9d1daeb20f2cad08d0afbc3c5af0aa4f091e308fec1e88d03b6fadba102ffc0cdaf01e68d94e977dbd38959000501b301eecced03000901b301fdc1eb03000501b30191f8a156e3ed27f0a117f6c70c000801b3018301000601b301a52183200da106001a01b301f801000808aa01000da32aed098613e7f4ffb8fb0980d88bb19506cda6ffe8a903809daebb8701e6c4e8d6d178e0fffccf36f1f4ad8120f7c5e7e70afd97a2cd0aa6b6e5e908ffefafe703b7bcf7a302fffabacd01e6afeffb77eddadb3fd7c5c322f3ee875e000902e101fea28103000601af018ea356e3ed27f6a317fa950b000811bb01c901000601af01af2183200da306001a01af01f501000609d601ad2af7098613f6ebc1ded50987bcc0e59b06d2a3eb9fc70382beeaf78901e7f2c0949f79bbfd84c1379ba1c7ef2190addea90b85b9f4e30aae988a870986d396a903ba8883ad03829bdce301e7ddb7d578c880f554000501b2018e948903000801b201058282ef04000501b20192fcad56e3ed2894ad188c9b0c000701b201d3a702000501b20142e12183200dad07001a01b201e70100050af401d702000db92b8309861488e091a5c1098fcecdd6ef06d8a085e1eb03859a99f2a501e9c2f5f7e37aa9938dfd37ccf1b4f321ae90ecc50b8fb0a4970ab7c082ab098ee4c4c503bd95abb90384f6ec9701e9addac179b4aee158000501b201addba503001201b20180b956e3ed28b8b918a1ef0b000701b201d6cb02000b01b201b901001a01b201d601000501b201d502000dbb2b850986148bde9ec6d30990fca594bd06d99fb4ecf10385d48cb1bf01e9e5d49dd97abbac8fc737d594878921b38c849f0b918481b50ab986d6b10990928c9f03bdd7c7bb0385b0d9b501e9d0b5d379c6b6b33fd7c5c323b2fcbf6000110fe5019496bb56e3ed28bebb18a5bd0c000701b201d79102000b01b201bb01001a01b201d401000501b201c702000dc52b8f0986149ad4e0ecad0997e0dac8c306de9ca0a48f0387f5c8edc101eb93abdba77b96a997b937fec1a1f721cbf3fae10b99a6d3cb0ac0e7facf0996f5f2e103c0a2d3c50387d1fbcb01eafdfdad7aa0dccd4084f9d323cda2c111bbc48b64000e01b20184c556e3ed28dcc518b7c30b000701b201d9ef02000b01b201c501001a01b201c6010005088601bd02000dcd2b97098614a6cd95f0f5099d97b8befb06e299dcd0a70389dd92eaa901ec9ea4f2ff7bdf8d9de1389fcbeacf21dfe0d9c90b9ff5c8c30ac782cae7099cac91c903c2abc3cd0389b9b0c301ec88e9f57ae8fb9540aae58b23e2a7a911c5ed8364000d01b60195dccd56e3ed28f4cd18c5fb0c000701b601c0ed02000b01b601cd01001a01b601bc01020000010700810fb502000dd32b9d098614afc7bdd4ab09a1a0bef7e506e597e9f1b9038b8aeaa7f701ed86bfe4e17c95d8a2bf38b8b3e19121eed2a0d70ba4f0e09d0acbd6c6f909a0b4e8d703c3f297d3038ae6f89d01ecf0fbab7b9f928b40c795d521ebc8bd11cdcbdd6e000e01a9019ed356e3ed2986d318d0e50b000701a901c2b302000901a901200dd303001a01a901b401000606c601d92ba3098609a5a9c5b0cf06e895f792cb038cb8c1e5c501edeedad6c37ccca3a79d38d19bd7d321fdc3e7e50ba9ebf7f70ad0aac38b09a4bdbfe503c5b8ebd9038c94bff701edd98ce17bd5a98140e3c69f21fab8d711d5aab75a000d01a90196e0d956e3ed2998d918dbcf0c000701a901c3f902000b01a901d901001a01a901ad01000601a901df2ba9098609a9b2cbe9b906eb9484b3dd038de699a39301eed6f5c8a57d82eeabfb38ea83ce95228cb5aef30baee78fd10ad4febf9d09a8c696f303c6ffbfdf038dc287d101eec19e977c8bbff740fff6e92289a8f111dd89915a000d01a40197a2df56e3ed29aadf18e6b90c000702cc01c5bf02000501a401378521831f0ddf07001a01a401a50100050a93010df12bbb098609b5cddf93f706f48eac97930391ef9fdbfd01f18fc69dcb7ea6cfba9539b4bbb1db22b98a849d0bbdd8d6df0ae2fab3d337000601a701cbd3bbf101f0f9d2b97dae84d941d588c722b5f9bf11f4a59f19000d01a80198e8f156e3ed29e0f11986f70e98a506cfcd03e5f315000b01a801f101001a01a8018f010100000f8902000df72bc1098609b9d6e5cce106f78cb9b8a503939cf799cb01f1f7e18fad7edd9abef339cda3a89d22c7fbcbab0bc2d3eeb90ae7ceafe540000601a801cd9a8ff701f1e1e3ef09000501a80141f1b99122c4e9d911fc83f90c000e01a801aaf756e3ed29f2f71991e10b000701a801cbd702000b01a801f701001a01a80188010200000f8502000dfb2bc5098609bcb294c7fd06f98b97ceb1039490dc97ff01f2bd9ddb997f81ccc28739dde8ccc922d1f1fadf0bc5fba8f50aeadbd7f140000701a5019ec7fb01f2a79a9308000601a50184aeed22cedf95128198b50b000e01a501d6fb56e3ed29fefb1998fd0b000701a501ccdb02000b01a501fb01001a01a5018401000502c8010dfd2bc7098609bddfec85cb06fa8ac6d9b70394caced79901f2dffc818f7f93e5c3d139e68b9edf22d6ed92b90bc7cf86930aeca2abf737000601a301cee0e3fd01f2c9f5a509000601a3018de9db22d3d9f31283e2d30b000d01a30199ecfd56e3ed2a84fd199ccb0c000701a301cd9d02000901a3011e0dfd03001901a3010f8102000502c301f502000e892bd30986078086e19bdb0397a5fdd2b501f4b0b1e4d3018080fbcd8d3a97db8be322f4d0a0d50bd1c5b5c70af5caa49b35000601a001d1ee8c8901f49a989109000601a001c6caef22f1baa71293a0870b000d01a0019af18956e3ed2aa98919b29f0c000701a001d0a902000b01a0018901001a01a001f401000602bd01932bdd0986078583ccd2f90399c7ba8eb701f5de89a2a10180dbf8d4ff3ac188a6d1238db897970bd9e887dd0afdabc8b9310006019d01d4b9989301f5c7dfeb090005019d0142f5f195238a9ffd12a0939d0c000d019d019bdf9356e3ed2ac79319c4a50c0007019d01d2f3020009019d011d0e9303001a019d01e9010100000edd02000e9f2be90986039ca2e989d301f7aebf85e50181c98edebb3af2d893d523ab9ba5b30be3deb7910b86d3c0dd350006019a01d7c6c09f01f79882d7090006019a01aed2a923a880b1070011019a019ce39f56e3ed2aeb9f19d9f90c0007019a01d5ff02000b019a019f01001a019a01dc01020000000ea72bf10986039e8ab386bb01f8b9b89dbd018291f2e4e33b93e2dcad23bf88849b0beaadac890b8cee90f507bba192ed03d9cfb0a701f8a2ef9f0188bbcbeb43d4bde123bbeba911af92fb098cc0e50491a98b02bdcbed019dbba756e3ed2b83a719e8b10cb2eb06cfcd03d88701e795798b43a921831c0ea70b8109cf0983038101e701a5694d372321150f0b07050301130ed30101019d00430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1409,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block20 (.nil))
      32 2804 0x11d302000ca329ed09861ec48da3bacd12a8eeaeeffb08a9ecacca95068dcfbaa5a902e3a48eee8701d595d5dbd16fd4bf97cf32e0cba2811eb9f9fae70a93a8d3cd09c38ce2e908a98bc2e70396aef6a302e383ebcd01f3e8fa955b000601bd0180e2a924f8d0c913aee0d10a92b2cf05a3c2af02e28de701878da37684cd24f5a3218e8116939527000701bd01adc902000601bd01af1ced220ca306001a01bd01d201000a0d9801ab29f509861ed880d197c512b4e6e3f4c308afa38ac0cd0691ccf6d1c102e58bd8eaef01d6a0cef3a9709da39df73381d5ead91ecde6d9cf0a99f7c8c509c9a7b38108aec1e1cf0398b7e6ab02e4eba0c501f587f0cd56000601b901af86c12590dae113bbb0a90a9980f705a6fad702e3f4cf0187e5ab6fa881258dab218e8116a1cd27000704c701afe102000504c7013dd71ced220cab07001a01b901c1010006068001af29f909861ee1faa8868112bae2feb6e708b1feb9bbe90693cbd4e7cd02e5ffbde9a301d6e68bbf9570c1d5a18b33929b8f851ed7dd89830a9d9f838109ccb4db8d08b19cf1830399bc9eaf02e5defb8101f5d7abe956000501d20147c698cd259cdfed13c1d8950a9ca88b05a8d6eb02e4e883018891af6fcc8d2599af218e8116a8e90a92c705e4c303988f31000b01d201af01001a01d201b9010100000a0f0414141c3016020e030204020e14000711a001119f02000cbd2a8709861f84e49888d312cfd5db9ee508bbbe9deb8b069ac79eb4f702e994dfa3d901d8d99fc8cf71c184ac9133cc8dce9f1efabbaef90aa8e98fd309d7a3a7b708badbe6f9039d8be2bd02e8f3f7d301f7edbb8b5b000601bc019797f725c6f1d713d7e3cf0aa7f19105aed9b102e7fbf90189abbd70cab725c3bd218e8116c28b0a9e8505e4c3039bdd01c9fb69e537851ced220cbd3c001a01bc019e01020000119702000cc12a8b09861f8eddeef78f12d5d1f5e18908be99cce6a7069cc5fccb8302ea88c4a28d01d99edc94bb71e5b6afa533dcd2f2cb1f84b1dead0aac90ca8f09dab0cfc308bdb6f6ad039e909ac102e9e7d28f01f8bcf6a760000601b901aeaa8325d2f6e313de8bbb0aab98a505b0b5c502e8efad0189d7c170eec325cfc1218e8116c9a727000701b901b5e302000601b901c52183220cc106001a01b9019601000604a901c72a9109861f9dd4b19ce912decc9dc4bf08c2a2d39f91069fc489ec9502ebb69bdfdb01da86f7869d729c81b48333f5bae98d1f93a3a5bb0ab18be1e909df84cbd508c1bfcdbb039fd6eec702eb9599e901f9b48f9156000601b901d1859525e4feb513e7c79d0ab0938305b2ffe302ea9cbb018a99c771a4d525e1c7218e8116d49127000801b901b501000601b901e32183220cc706001a01b9018b01000609f901c92a9309861fa2d19cd48712e1caaae5d108c3d0aadcdf06a0c3b8f79b02ebf08e9ef501daa9d5ac9372ae9ab5cd33fdddbba31f989ebd950ab2dfbf8709e0cb9fdb08c2ed959503a0998ac902ebcf878701f9dbecdf0188bbcbeb48dcce9b25eb80fb13eadb930ab1e6cd05b3eded02ead695018aafc971b6db25e7c9218e8116d7df0183000701b701b7fb02000501b7013eed2183220cc907001a01b7018701010000118102000ccd2a9709861faccaf3c2c312e7c6c5a7f508c6abd9d7fb06a2c2978da702ece3f39da901daef91f7ff72d2ccb8e1348ea2dfcf1fa294ecc90ab686f9c309e3d8c7e708c5c8a4c903a19dc2cd56000601b401b2e88aa104000901b401e183d103000501b401d0abd503a092e7018adbcd7998c356e3ed25f3cd16defb17000701b401b98702000601b401812183210ccd06001901b401118002000605da01d32a9d09861fbbc1b5e89d12f0c0ed8bab08cab4e090e506a5c0a4aeb902ee91cadaf701dbd7ace9e1738997bdbf34a78ad6911fb186b3d70abb82919d09e8acc3f942000601b701a2e496d304000701b701bd9bff03000901b701ebeecf03000501b701d3bfcb03a1d8f9018b9dd379d29d56e3ed2685d316e9e517000701b701bad902000601b7019f2183210cd306001a01b701f501000502ef01f302000cd52a9f09861fc0bea19fbb12f3befaacbd08cbe2b7ceb306a6bfd3b9bf02eecbbd9a9101dbfa8b8fd7739bb0bf8934afada8a71fb681cbb10abcd5eebb09e9f397ff46000601b801a3a6b2d504000601b801b3d9ccc904000901b801efbcf903000501b801d4c69d03a29aff018bb3d579e5bb56e3ed268bd516edb317000701b801bb9f02000601b801a92183210cd506001a01b801f2010203000705cd010cdb2aa509861fcfb4e3c59512fcb9a28ff308cfebbe879d06a9bde0dad102eff994d7df01dce2a681b973d1fbc3e734c8959ee91fc4f392bf0ac1d1869509eec7949143000601b701a4ed86db04000601b701b4aedea704000801b70116faa7f70cb3fba106d7da9303a3e191018bf5db7a9f9556e3ed269ddb16f89d20000701b701bcf102000601b701c72183210cdb06001a01b701e70101000010d702000ce52aaf09861fe8a4fcd9ab138bafe4b5cd08d6cff3bba306aebacc91ef02f29ad193e101de8ffdbf8774acf8cbd934f1c2b9d71fdddb89810ac9f3d8ab09f6a8b8af07bba192ed03a7b892e502beb5dbcf019ec692b756ebdee72dbec3f9178cafc90cb3fba105e586a903a6abaf018ce3e57affab56e3ed26bbe5178aa30188000701af01bfcf02000501af013ff92183210ce507001a01af01d60100050789010cf92ac3098613a99ce9818108e498dea3af06b8b4a380ab02f6ddca8be501e0ebacbaa375e2f2dbbd35c49cefb3208faaf6850adab8fcd70a85eb80eb08e3b2ce8503acceaaf902f6bbc4d701e0d6f68174f2baa155000501af0185b4e503000901af01eebeb303000501af018ebff956e3ed26f7f917aeaf0c000701af01c58b02000601af01dd2183200cf906001a01af01b501010000000cff2ac9098613b29790e4b708e8a1e4dc9906bbb2b0a1bd02f88ba1c9b301e1d3c7ac857699bde09b35dd84e5f5209e9cbd930adfb494b10a8abefcfd08e7bba59303ae94feff02f7e98cb101e1bf87b775a8d1975b000501b3019598b303000901b301f0def503000601b30181ff56e3ed2789ff17b9990b000701b301c6dd02000501b30140fb2183200cff07001a01b301ab0101000001070081000d832acd098613b893aba6db08eafd93d7b506bdb18eb7c902f8ff86c7e701e29983f7f176bdefe3af35edca8aa120a892ecc70ae2dbceed0a8dcca58908ea96b4c703af99b78302f8dce6ed01e284bddb75cce0bb5f000501c6019fdae703000a01c6019fa102000601c601ae8356e3ed27968317c0b50b000701c601c7e902000601c6018f2183200d8306001a01c601a501010000060218120618641e320309010c12000702e90110a302000d852acf098613bb91b8c7ed08ecaaeb958306beb0bdc2cf02f9b8f9878101e2bbe29de776d088e4f935f5ecdcb720ad8e84a10ae4afac8b0a8f92f98f08ebc3fca103afdbd38502f996d48b01e2a798ed75dee88d59000501b201a4fc8103000901b201f2ffb703000501b2018fc48556e3ed279c8517c4830c000701b201c8af02000501b20141992183200d8507001901b20110a2010200000fff02000d9d2ae7098613defad7d5c508fccf84f8ab06caa8f2c79702feefd6fdb901e5dccde4ef78aab4f7f136d98cb6bf20e8d4a0d90af89c8af30aa1e2e9d708fbe6d8d903b5f6a39d02feccf2f301e5c7dec577b7c3e53fd7c5c322e48ab911af92fb098cc0e504fc81bf02bdcbed0191cc9d56e3ed27e49d17efab0cb2eb06cfcd03cef701e795798b42912183200d9d0b8109cf0983038101e701a5694d372321150f0b07050301130ffe010201b6003d0101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1409,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block21 (.nil))
      27 2158 0x5021846025b051830081e07030d000d03a701cf299909861cf39283aae111abbe8280870cb1aca6808507f0edd2aec905e3ea80d5ad02d0a4c68fc301c9e2dda2f569d8a4d5ab30859ca6e51ce9c497a309cdec87e10981f598ed07f091ffa30380d1ddcf02d085ffe101e6e49ec95c000601be019ae6ad22fbe5cd12aa9bf509ccfcab04ffb38b02cf96a37ff0cf69eecf22f8cf218e8114fbc909c3e705e4c30396cd2f000601bf018b1ced230bcf06001a01bf019901000603a801d1299b09861cf88eeee1ff11aebc8fa1990cb3bd9d97db07f29ba9ec9705e4e9afe0b302d0deb8cedd01ca85bbc8eb69eabdd6f5308dbef8fb1ceebfaefd09cfbfe4ff0983bbecf307f1bfc6fd038193f9d102d0bfecff01e78bfc975c000601e901a6afb32381e89312adafeb09cecff50580a19502cfcffd018086d169eecf22fed1218e8114ff9709c5b905e4c303979330000601e901951ced230bd106001a01e90193010100001e0b340915011a0c0c070a041100060ae2010103102003081f010103310c0c010e0f000a0f98010bd5299f09861d8288c5d0bb11b4b8a9e3bd0cb7df8bc78707f4f6d8e7b305e6e88df6bf02d1d29dcd9101cacaf894d76a8eefda89309e849da71cf8b5deb109d2e79fbb0986c994ff07f49ad6b1038298b1d502d1b3c7bb01e7dbb7b35d000601bf01bdc1bf238ded9f12b3d7d709d1f7890581fda902d0c3b10180b2d569eecf238ad5218e811586b309c8dd05e4c303989f30000601bf01a91ced230bd506001901bf01138901010000000bdb29a509861d90ff87f69511bdb2d1c6f30cbe91f18e8907f8ffdfa09d05e9e69b97d102d2fff58adf01cbb39386b96ac5badee730b6ec93e91d87a7a5bf09d7e2b795098b9d919107f8a3adbf0383df85db02d2e18f9501e8d2d09d64000501bc0143e09cd1239ff4f112bd93b909d6f1e70584c7c702d1f0bf0180f4db69eecf239cdb218e8115919d09cdd305e4c30399f131000501bc013ac71ced230bdb07001a01bc01f90101000012db02000be729b109861daeec8cc1c911cfa7a18ddf088191ec91f105efe2b5d9f502d5dba485fb01cd83c8e9fd6bb2d0e8a330e8bc80ed1da58ab3db09e1d8e6c90994c589b50880b4dbdb0386ecade702d5bc9ec901eac181f160000601b901a5d2f523c4849512d08afd09e0e7a30589dc8302d4cadb0181f8e76ac2b523c0e7218e8115a6f109d7bf05e4c3039d9530000601b901831ced220be706001a01b901060ad7010bf329bd09861dccd9918cfd11e19bf0d4cb0889a3f983c505f5ded09c9902d8b6d3819701ced3fecdc16c9fe6f1df319a8bedf11dc2edc1f709ebcf95fd099ded81d90888c689f70389f9d5f302d897adfd01ecafb3c557000501d00144eb899923e893b912e382c109eadcdf058ef0bf02d7a4f70182fcf36baed923e4f3218e8115bcc509e1ab05e4c303a0b901c9fb69e53bbf1ced220bf33d001a01d001bd0101000005131815032e021413110f020c12000704c70112ab02000bfb29c509861de0ccbee9f511ed94a5d993088edad6f9fd05f9dc8cc8b102da9e9cfdff01cfdef7e5996ce8caf88731bb96b6c91dd6daa0df09f29e8af509a487d1f1088dfca8df038c82c5fb02d9fee2f501edcea9fd5b000601bc0199adb124809dd112efd29909f1ab870592a8e702d98bdf0183d4fb7383f523fcfb218e8115cafd27000701bc01a2d102000501bc013be71ced220bfb07001a01bc01aa01020000128f02000c8729d109861dfeb9c3b5a911ff88f59fff0896ece3ebd105ffd8a78ad502dcf9cbf99b01d1afadc8dd6dd5e181c331ece6a3cd1df4bdaefb09fc94baa909adafca9508968dd6fb038f8fee8702dcd9f2a901efbcdbd160000501b90145dee3d524a4acf51382c9dd09fba0c30597bda302dbe5fb0184d98773f7a924a187218e8115e0d128000701b901a5f502000601b901a31ced220c8706001a01b9018e010006038b018d29d709861e8db085db831288839d83b5089af5eaa4bb0682d6b4abe702dea7a3b6e901d297c8babf6e8cac86a13285ce9a8f1e83aef6890a818fd28309b283c6a7089a96ae890390d6c28d02de87ba8301f0b3f4bb56000601d20181bee724b6b4c7138c85bf0a809ba1059a87c102dd938901859b8d74b18324b38d218e8115ebbb27000701d201a7c702000601d201c11ced220c8d06001901d2011281010100000e1619021602040d0402192d03010e150008038701f902000c9129db09861e97a9dcc9bf128dffb7c5d9089dd1999fd70684d592c1f302df9b88b59d01d2dd8586ab6eb0de89b5329693bebb1e8da5a5bd0a84b78cbf09b590eeb3089cf1bdbd0391dafa9102defb94bf01f183afd75a000601b90198d0f324c2b9d31392adab0a83c2b5059be3d502de86bd0185c79174d7bf24bf91218e8115f2d727000701b901a8d302000601b901d51ced220c9106001a01b901f80100050387010c9729e109861ea6a09eef991296f9dfa98f08a1da9fd8c10687d39fe38502e0c8dff2eb01d3c59ff88d6ee7a98e9332aefbb4fd1e9c96eccb0a89b2a49909b9e4eac508a0fa94cb0393a1ce9702e0a8dc9901f1fac8c157000601ce01bbac8524d4c1a5139be98d0a88bd93059eadf302dfb3cb0186899775919924d197218e8115fdc127000701ce01aaa502000501ce013cf31ced220c9707001a01ce01eb010100001b0533100831151801030a10000701c10111db02000c9f29e909861eba93cccc9112a2f294add708a790fdcef9068bd0dc8f9d02e2b0a9efd301d4d0998fe56fb08d94bb32d085fdd51eb083cbb30a9081999109bfffbadd08a6b0b3b30395aabe9f02e290919101f399bef90188bbcbeb46e9d09d24eccbbd13a8b8e50a8f8bbb05a1e69b02e19ab30186e19f75de9124e99f218e81168bf90cb2eb06cfcd03acbd01e795798b3d9b1ced220c9f0b8109cf0983038101e701a5694d372321150f0b070503011311da010201ba00310101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1409,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block22 (.nil))
      23 2102 0x14d102000b9328dd09861bddf0ecb1dd10d1f6f49deb0bf1b0aeb9f107c89391f6a505c5fcfc89f903fb908fbdfb02c2dbdba7b701c1d0d0b1a165b6b6a5ff2e8d8d85d11bd4d4d097099c9c9add08d3adbfb907c7bb989702f18f959302c2beb2dd01ddbca6a564d5cbcb40bfd6f921c7999911cbc6a1099bb0ff04e5ccdf02c1d3977adc936b9bdd21c493218e81148fa50992cb0195000501eb019901000601eb01df1ced240b9306001a01eb01d001000503c50101021a390201141a0e0d0702030e0000001b04040f0a170115160e0f310c1e000b09d4019528df09861be2edd7e8fb10d4f581befd0bf3c1a5d1c707c9c0e9b3f305c6fcab94ff03fbeb8cc5ed02c395cde6d101c1f3aed79765c8cfa7c92e95afd7e71bd9cfe7f1099deff7fb08d4f493bf07c8e8dff102f1d1b19502c2f89ffb01dde483f364e7d39d40cb9fff21cd9bdf11ceda97099d84c904e6bae902c28cf17af2956baefb21ca95218e811492f309949d05e4c30386df0196000601da01e91ced240b9506001a01da01c9010100001525191917010e160e1402010c12000706a20114bd02000b9928e309861bece7aed7b710daf19c81a10bf7e39480f307cc9c98af8f05c8fb89ab8b03fda186d5d102c489b2e58501c2b8eba38365ed81aadd2ea5f4fc931be3c697a509a197b2b708d881bbcb07cbc3efa502f2d5e99902c3ebfab701deb3bf8f658be2c140e2b28b21d9a0eb11d5828309a0abdd04e896fd02c380a57b9e996bd5b721d699218e81149a8f0997c105e4c30387eb019b000501c00137fd1ced240b9907001a01c001bc01000501c001a902000b9f28e909861bfbddf0fd9110e3ebc3e4d70bfe95f9c7f507d0a59ee7f905cbf996cc9d02c5b78aa2d301c3a18694e566a3ccafbb2ebedcf2d51bf2b7deb309a692ca9108dcd5b7dd07cfccc6b302f49cbd9f02c599c29101dfaad7f965c1f9b741858d9d21eba8bd11debde509a5a6bb04eae19b02c4adb37be09f6c8f9121e89f218e8114a4f9099cb705e4c30389bd0194000601c1019b1ced230b9f06001a01c101a801000501c1018f02000ba728f109861c8fd19eda8910efe3f8e99f0c86d9d6a6cd07d5dbfcdeb105cff6d2f8b502c79ed49fbb01c4abffacbd66ecb0b5e32edfe7bbad1c86a4bd9b09ace1bf8908e2f087f507d582e59b02f6a5ada702c780f78901e0c9ceb160000601c101b3b1b52283b2d511eb8dbd09abf4e304ee99c302c6949b7cb8a76cdc892280a7218e8114b3b109a2ff05e4c3038bd52f000601c101c31ced230ba706001a01c1018e01020000148302000bab28f509861c99caf5c8c510f5e093abc30c8afbc4d5f907d8b7abd9cd05d1f5b18ec102c892b99def01c4f1bbf8a96790e2b8f72ef0acdfd91c909aeccf09b088f9c508e5fdb08107d7ddf4cf02f7a9e5ab02c7f4d1c501e19989cd66000601db01cac3c1228fb7e111f1b5a909af9bf704eff5d702c787cf7ce4ab6d82c5228cab218e8114bacd09a6a305e4c3038ce12f000601db01d71ced230bab06001901db011482010200001d010c0c090c0219150201051e0d021401021219000803af01fd02000bad28f709861c9ec7e0ffe310f8dea0ccd50c8d8cbbedcf07d9e583979b05d2f4e099c702c8ccabdd8901c5949a9e9f67a2fbbac12ef8cfb1ef1c959684a909b1dcd6e308e7c4848707d98bbca902f7ec81ad02c8aebee301e1c0e79b60000601d801d68cc72295baa711f4c99f09b0efc104f0e3e102c7c1a97cfaad6d95e32292ad218e8114be9b09a7f505e4c3038da72f000601d801e11ced230bad06001a01d801fc01020000130102020b03160b010c1f04010513311016000b03bd01b328fd09861cadbea3a5bd1181d8c8b08b0c93bfa1b4d107ddee89d08505d5f2edbad902c9fa839ad701c5fcb5908167d9c6bf9f2f91b7a8b11ca487cbb709b6d7eebd08ec98809907dd9493b702f9b2d5b302c9dc86bd01e2b880855c000501d70141f8e7d922a7c1f911fe858109b5ea9f04f3adff02c8eeb77dbcb369eecf22a4b3218e8114c98509aceb05e4c3038ef930000501d70138ff1ced230bb307001a01d701e9010100005408100510010101181006041612000901e70113c702000bbf298909861ccbaba7f0f11193cd97f6f70ca0a4ecc2d507e68096c1d905dbef87fcfd02ccd5b295f301c7cceaf3c568c6dcc8db2fc38795b51cc1ead9d309c0ce9df108f5bff8bd07e5a5c1d302fcbffdbf02ccb795f101e4a6b1d961000601e601be9dfd22cbd19d1290fcc509bfdfdb04f8c2bb02cbc8d37ec0bf69eecf22c8bf218e8114ded909b6d705e4c303929d2f000601e601bb1ced230bbf06001a01e601c6010200000b17110803170217310d0b010c00000009020b020305132f0d0b1f1515010e24000a0386010bc9299309861ce49bc1858711a2c3da9cd10caaf9c0b98307ece4cbf5df05e0ebf3b49b02cef6eed1f501c8fac2b19369a1d9d0cd2fecb4b0a31cdad2d09509c8f0f08708fda19cdb07ec89a89502ff8b89c902ced8b88701e5ed85df5d000501c10142f88b9b22e9ddfb12a0e09309c881cd04fce8ed02cde9957faec969eecf22e6c9218e8114f0df09bef105e4c30394fb30000601c101ed1ced230bc906001a01c101a90101000013a502000bcb299509861ce998acbca511a5c1e7bde30cad8ab7d0d907ee92a3b3ad05e1eba2bfa102cfb0e1918f01c99da0d78969b3f2d2972ff4d782b91cdfcde7ef09cac4cda508fee7f0e107edb6efef02ffcda5cb02cf92a5a501e694e3ad0188bbcbeb4383d4a122efe0c112a3f48909c9d59704fdd6f702cea2ef7fc4cb69eecf22eccb218e8114f4ad09c0c305e4c30395c101c9fb69e539f71ced230bcb0b8109cf0983038101e701a5694d372321150f0b070503011313a4010201c400270101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1409,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 131 0xffb0200050601f70100050601e90100050601d90100050601d70100050601c90100050601bf0100051d01b702060219365c1307020438020b0c050fb5020300000faf1800050601a701000506019101000506018b010005060185020100000f830700050601f70100050601eb0100050601dd020100000ed502010900430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1409,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block24 (.nil))
      36 215 0x11ed0200051b01dd021b020231191a010711310a0511db1000051f01d50100051f01c502060c0501241c38071114020101010e0511c31400052101bd0100052101a1020807020f100e0e2b2f020c06030101021005119f0203000011991c000506018f01000506018b0201000011830700050601f90100050601f50100051f01eb020318070e032409330b06040102010e0510e91400053301d90100050601b70100050601af0100050601a70201000010a5020704071f171603160110091814030101100510a302030000108102012400450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1409,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block25 (.nil))
      35 271 0x14ab0200050601930201000014850700056f01ff021e05010e0817022802070a280c030503100513fd1600051d01ed020102011b0317017806120610021206120601120513eb1800051901c90210081a260a14011b1104051501010e0513c71400053901ad0201041a132c0207161306010c0105061100063f0113a702000521019d020e0a16020710011718012d14010303011005139b02030000139702010000138d0222180911230c010a2f03010405010101100502000012fd3a00050601dd0100050601bf0100051f01ad020a060502050444380d01021701010e0512ab0203000012910201000012830201000011fb02130a040308270114170202200f1b0e0511f902033b00450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1409,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 158 0xffb0200052301f90209030a331701060a0601011815031102050112050ff71800053901eb0100050601d90100050601d70100050601c90100050601bf0100052101b7022f0518040f050d08010230051101010110050fb5020300000faf1c00050601a901000506019301000506018b010005060187020100000f850700050601f70100050601eb0100050601df020100000ed502010900430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1409,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block27 (.nil))
      36 234 0x11ef0200051f01dd02021818100e0902041b1d080602040e0511db1400051d01d50100051d01c502320f1309050b0903011022170c0511c31200052101bd0100052101a102080d03081018180b050107161f0310011005119f02030000119b1c000506018f01000506018b0201000011830700050601f90100050601f50100051f01eb020303011423185f0f1e0c100414010e0510e91400052d01d90100050601b90100050601af0201000010a9020f080210091008220d19181401020101100510a71c00051701a5020c400f200118110303060b090c0510a302030000108102011a00450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1409,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block28 (.nil))
      35 260 0x14ad02000506019301000506018702010000148102040218151b0710011304220107080e0513fd1a00051501ef021109065a1815080310010a0513eb1000051901cb02091118110202031e1209050207020e0513c71400053701ad0219012f03181005180102180306090601100502000013a91900051f019d0204080408181807072218140402170e05139b02030000139702010000138d020704012a2f0602091711090d01020e0502000012fd3600050601df0100050601c10100051f01ad020f081a30100107110f10031401010e0512ab0203000012930201000012850201000011fb021109300d0b0c0506012f010509020801100511f902033d00450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block30 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons rankEight1155Head1231component_07Block3 (.cons rankEight1155Head1231component_07Block6 (.cons rankEight1155Head1231component_07Block9 (.cons rankEight1155Head1231component_07Block13 (.cons rankEight1155Head1231component_07Block16 (.cons rankEight1155Head1231component_07Block19 (.nil))))))))
      18 1365 0x14a5021905193b07040315031806030f010e12000833019f01000a33010b029101a50203020109010e260802541d011e1d09040502120514a102030000149d020120000601ee010c0b8a010a0c02170d0c13041e1307040d010e0f000801c801a102000b9328eb09861c8193d5f7f310e78be6e1c50c80bfa4ea9f07d1e2baacab05cd83f7cb9702c5f693b9b901c3c6f288ef66b7b5d3f12ec7de9abf1bf7ebdcd909a7f99ef308deadedd707c7bb989702f4e4cf9d02c2beb2dd01dfd5fcab65d5cfe540bfd6f921f1eff711cbc6a1099bb0ff04ebd99102c1d3977bf89d6b9bdd21c49321b88f148fa50992cb018e000501d5019901000601d501df1ced230b930b8f08001801d501a001000809aa010c0801149102010400060395019528f109861c90a2cca8a110f094e0fec70c86fcc5a3c507d5f294e88905d086f5d4ed02c7a686f88301c4b0b7aeb566eed9f9eb2ee0eedaa51c86f5cfe309acfcc5a108e389b8ad07c8e8dff102f6ade88f02c2f89ffb01e0ced889668cbfa740cb9fff2284958d11ceda97099d84c904eea7cb02c28cf17cbb8f6baefb21ca9521c4931492f309949d05e4c30386df0190000601c001e91ced230b9506001a01c0018d01010000148102000b9928f509861c9aacc5f39510f69add91f30c8ba5b09f8907d8d1fbe59d05d288f4b0d102c89ba9a1df01c4f6e5c7b96793c7bde72ef1cf84e91c90fc9cbf09b0a9b49508e69bea9107cbc3efa502f7b3f8db02c3ebfab701e19f959d66b189d340e2b28b2290adf111d5828309a0abdd04f086c702c380a57ce7db6bd5b721d69921c493149a8f0997c105e4c30387eb019a000501d50137fd1ced230b9907001901d5011480010200000401010101012521016c0e1818190e15000a0684010b9f28fb09861ca9bbbca3c310ffa3d7aef50c91e2d0d8af07dce1d6a0fb05d58bf2baa702c9cb9ce0a901c5e0aaecff67caebe3e12f8adfc4cf1ca0868fc909b5acdac308eaf7b4e707cfccc6b302f8fd91cd02c599c29101e297f0fb66e7f99541858d9d22a2d38711debde509a5a6bb04f2d58102c4adb37daacd6c8f9121e89f21c49314a4f9099cb705e4c30389bd0191000601c0019b1ced230b9f06001a01c001ed0101000013d502000ba7298309861cbdcfafb9ab118bafcfd5cd0c9ab4a6cfb707e2a1a49ba305d98feff1ef02cbb5e1b3e101c6ed879f876894c6ebd92faca099d71cb493a98109bc86b8ab08f19c98af07d582e59b02fb89b2e502c780f78901e3b8eba367b18ded41b3b1b522bb84cf11eb8dbd09abf4e304f692f902c6949b7e83e56cdc892280a721c49314b3b109a2ff05e4c3038bd5019a000601c001c31ced230ba706001a01c001d401000501c001c902000bab298709861cc7d9a9849f1191b5cbe8f90c9edd91cafb07e5818b98b705db91eecdd302ccab83ddbd01c7b3b5b88b68b9b4afd52fbd80c49b1cbe99f5dd09bfb3a79f08f4aeca9307d7ddf4cf02fc8fc3b102c7f4d1c501e489a8b767d5d89941cac3c122c79db311f1b5a909af9bf704f7f1f502c787cf7eb0b16d82c5228cab21c49314bacd09a6a305e4c3038ce10194000601c001d71ced230bab06001a01c001c80102000013c302000bad298909861cccdea5e9d91194b8c9f2cf0ca0f1c788dd07e6b0fed78105dc92edfbc502cce5d4f2ab01c7d6ccc4cd68cbeb91d32fc5b0d9bd1cc39d9c8b09c189ded908f5f7e38507d98bbca902fcd2cbd702c8aebee301e4b1c78167e7fdaf41d68cc722cda9e511f4c99f09b0efc104f8e1b302c7c1a97ec6d76d95e32292ad21c49314be9b09a7f505e4c3038da701c9fb69e538e11ced230bad0b9309cf0983038101e701a5694d372321150f0b070503011313c2010201c300210101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1399,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2108 0xfe902000dbb2afb098613f9bdfaae950988d6abfddb06d394d3ba870382f28ed4c901e891a2b2df79cc8bf68137a2cb9eaf2194e0abe90b86f5b9a30aafc884c70990928c9f03bac2d6ed0385b0d9b501e9d0b5d378d880b53f9dd8a521b087d5119fafad65000e01d5018fed56e3ed28bebb18a5bd0b000701d501bc9b02000b01d501bb01001a01d501e80102000008021b430302181201020e0e0c0000006c0c2b032d1d0b0d0a0b02020c22000a12b1010dc52b8509861488a6f586eb098fb4ccbda506d88cfcacf9038591c494b701e9bddc8ca17aa6b6aaff37cbd2f0d121adb1dd970b8f90c9dd0ab7a2a2b90996f5f2e103bd8bb6930387d1fbcb01eafdfdad79b1d4cb3fcae39521c8edab11abd59d61000d01b20193fd9356e3ed28dcc518b7c30c000701b201bee502000b01b201c501001a01b201db01000509b601d102000dcd2b8d0986149494bdcde30994e6b3a3ad06dc86e9efa10386f7bbe18f01eac7d787897aeed8a29737ecbfb2b921c18cb7ef0b95d9bda50abdb7a0e1099cac91c903bf92b5cb0389b9b0c301ec88e9f579f9b1c33ff0ac9d21dcd8a311b5f4e564000d01b60194d4cb56e3ed28f4cd18c5fb0c000701b601c0ed02000b01b601cd01001a01b601d0010203000605b6010fc902000dd32b930986149d86d482fd0998ebe0aff306df829c80ff0388a3f5bad101ebaf93a3977ba4f1dbc9388590e3e721cff0bbf10b9ad093fb0ac286ffbf09a0b4e8d703c0d7d595038ae6f89d01ecf0fbab7aaf979d408cc38321ebc8bd11bdccbb65000e01b201969556e3ed2986d318d0e50b000701b201c2b302000b01b201d301001a01b201c801000507f601c102000dd92b99098614a5f8eab897099cf18dbcb906e1fdce92dd0389d0af949301ec96cfbfa57bdb8b94fb389de2959521ded4bff30b9fc6ead10ac6d6de9d09a4bdbfe503c29cf4df038c94bff701edd98ce17ae4fcf740a8d9e921fab8d711c5a49164000d01a90195d7df56e3ed2998d918dbcf0c000701a901c3f902000901a901200dd903001a01a901c001000507e6010ddf2b9f098609a0f6bac8ff06e4f980a4bb038afce8edd501ecfe8bdbb37c91a4cead38b6b3c6c321edb8c3f50ba4bdc1a70acba6bcfb09a8c696f303c3e294a9038dc287d101eec19e977b9ae2d140c4f0cf2289a8f111ccfbe75b000d01a5019699a956e3ed29aadf18e6b90c000701a501c5bf02000901a5011f0ddf03001a01a501b901000602ce01f12bb1098609ad86c1eed106edeb96d9d5038f8295fa9b01efb4c0afdd7db3f0fac33980a7dacd2299e4cffb0bb3a1c5a90ad995d99536000601a901c8b1f38701f0f9d2b909000601a90199b58122b5f9bf11e482e90b000d01a90197de8756e3ed29e0f11986f70c000701a901ca9102000b01a901f101001a01a901a301000808f401000df72bb7098609b18beefb9706f0e6c8ebb30390aecfd3dd01f09bfccbeb7dea8ab3f53998f98bfb22a8c8d3fd0bb8989bff0adde5b7f338000601a501c9f792d101f1e1e3ef09000601a501b5cbe722c4e9d911ebdabf0b000e01a5019fd156e3ed29f2f71991e10b000701a501cbd702000b01a501f701001a01a5019b01010000000dfb2bbb098609b3e4e2ae9b06f2e3bfccc70391a1cbba8901f0e0fa899f7e8e9bafc139a9afacef22b2b681a90bbbbcd5e30ae0eff7873d000601a801cafad2ad01f2a79a9309000601a801c8b0ab22cedf9511f0eaa30b000e01a801cbad56e3ed29fefb1998fd0b000701a801ccdb02000b01a801fb01001a01a80197010100000f9502000dfd2bbd098609b5919c87dd06f3e1fafd910391db89ad9f01f183b8e7f97ea0a3eda739b1cabda922b7acd7ff0bbd8ef2d50ae2b596d140000601a201cbbcb29b01f2c9f5a509000501a20141d1e2cd22d3d9f311f3b2950c000d01a20198e19b56e3ed2a84fd199ccb0c000701a201cd9d02000501a20136d320e51e0dfd07001a01a20194010200000f8702000e892bc9098606f9d8dfa0cd0394b3fce0a301f2d2b1a0957f8cd6e08b39e2eda08522d4f4e0830bc6fca0810aebd4d48d3a0006019f01cec6f1af01f49a9891090006019f018a909922f1baa71282e1c10b000d019f0199e4af56e3ed2aa98919b29f0c0007019f01d0a902000b019f0189010019019f010f8602000602c201932bd3098606fed18893bf0396d3b2a09101f3feeaf9d77fe78195893a8bf4f2a722edc691b10bcf97b0bb0af3aef1ff30000601a301d18fd0d501f5c7dfeb09000601a301b98bc3238a9ffd128fc8fb0b000d01a3019ad1d556e3ed2ac79319c4a50c000701a301d2f302000b01a3019301001a01a301fb010100000eef02000e9f2bdf09860784c7ecb6fb0399aca5d39501f5cde3b1f30180d3b487ed3abd97d583238b8e99b50bd984dde70afcceafbb3b0006019a01d49a8fe901f79882d7090005019a0142f1b98f23a880b1080011019a019bd4e956e3ed2aeb9f19d9f90c0007019a01d5ff020009019a011d0e9f03001a019a01ee01000502b9010ea72be70986039b929d9fed01f6d7deacdb01819bd5ff853ade8496eb239ee8f48d0bdfcdd1af0b82e3ade307b4bdacab03d6a18fa101f8a2ef9f0187bfcfbd4397829723bbeba9480011019f019caca156e3ed2b83a719e8b10c0007019f01d88702000b019f01a701001a019f01e501010000010700810ed502000eb72bf7098601f8ebd4a2ab0182ac99edb53b9fdd9abb23c69ea9bd0becdfb8bf0b8f8daab309e49ae9eb03daaf8e9103a1b3cdf901cba6bcf571eb95a13f9dd8a51cdef9cb119fafad09849ef3048dc89d02bbabab019ddb9156e3ed2bb3b71a85a10cb2eb06c9cb03dc9701e5c3789d43a920e51c0eb70af709cf0983038101e701a5694d372321150f0b07050301130ed4010201a200390101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1399,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block31 (.nil))
      33 2572 0x1e55020101011d1b030703040c0d000715c10111a502000cc72a8709861f81a4dd9acf12cdc99ea9c908bac499b5e70699eddfb8c302e8ec88bccd01d8c0ebbdfb71b49ff5e533c6a5e48b1ef6fd88ed0aa7d4adcf09d697dd8308c1bfcdbb039cdd9f8102eb9599e901f7d1c5e75b000601bc01d1859525c2d4a313e7c79d0ab0938305ae8c8502ea9cbb01899c8171a4d525e1c720eff716d49127000801bc01b501000601bc01e320e5220cc706001a01bc01a401000501bc01a102000cc92a8909861f869d868dc112d0c4d0bba708bbf0d38fa9069aec9ae98d02e9a5c6afe301d8e3aa9cd571c6a8b3cb33cec0f4c51efbf3dfc30aa9a6cac109d7dcfccd08c2ed9595039d9efeef02ebcf878701f7f8ffa90187bfcfbd48dcce9b25c8d1ad13eadb930ab1e6cd05aef9ab02ead6950189b1ef71b6db25e7c920eff716d7df0187000701b701b7fb02000501b7013eed20e5220cc907001a01b701a001020000119902000ccd2a8d09861f908dd7f3a512d6bbb4dee308bec9c6c2ad069ce991caa102ea98c2968f01d9a8a7da8971eab9af9733def795b91f85e18cef0aaccb84a509dae7bbe14c000601b4019ea2becb04000601b401b1c5d1d704000901b401ccada703000901b4019d98e10189ddcb7998c356e3ed25f3cd16defb13000701b401b98702000601b4018120e5210ccd06001a01b4019801000602eb01d32a9309861f9ef6d2cbfb12dfadcb93fd08c2cef3cef3069fe4c3dbff02ebc4fbefd101da8fe3f69772a0d2e8c933f7c8c6e71f94c590f10ab1c1dafb09dfb79abf42000601b7019fe7de9504000701b7019a01000b02eb01d78eb903000901b7019eddbf018a9f9579d29d56e3ed2685d316e9e513000701b701bad902000601b7019f20e5210cd306001a01b701050cd001118b02000cd52a9509861fa3eefbbeed12e2a8fda5db08c3fbada8b506a0e2ff8cc902ebfeb9e2e701dab2a2d4f172b2dba6af33ffe3d7a11f99bbe7c70ab393f7ed09e0fcba8947000601b401a0a9be8304000601b401b2b6acef04000901b401dad9bf03000901b4019f9f89018ab58379e5bb56e3ed268bd516edb313000701b401bb9f02000601b401a920e5210cd506001901b401118a02000505d2010cdb2a9b09861fb2d7f697c312eb9b93daf508c880dab4fb06a3deb19ea702edaaf3bca901db99def0ff72e8f4dfe13498b588cf1fa89febc90ab88acec309e5cc98e743000601b401a1eeddcd04000601b4019dca968904000901b401e5bad103000901b401a0e3e7018af6cd7a9f9556e3ed269ddb16f89d13000701b401bcf102000601b401c720e5210cdb06001a01b401ff0100050ea4010ce52aa509861fcbb1c2d5fd12fa848eb3cb08cedefaf4c506a8d6da919902efcaa8fc9701dcc698cac173c39f94df34c1bcdaf11fc0f19cf70ac0a5defd09eda6b6d907b4bdacab03a4b7bcf302bc94b9b9019ec692b7569cece12d959abf16f7b1ef0ca8d8d705dfe58f03a3abd9018be3f37affab56e3ed26bbe5178aa37f000701b801bfcf02000501b8013ff920e5210ce507001a01b801ed010005049901cd02000cf92ab909861ffce4dbd2f11397d683e4f708dc9bbbf3d906b2c7abf6fd02f48993fbf301df9f8bfdc574f7f3fedb3593cbffb51ff293ffd30ad0dbfff109fcdaf2bd08e3b2ce8503a9c8fbbf02f6bbc4d701e0d6f6817488a1d75e000501b20185b4e503000901b201eebeb303000501b2018dbebf56e3ed26f7f917aeaf0c000701b201c58b02000601b201dd20e5210cf906001a01b201cc0102000010c302000cff2abf098613a0c89a9a9108e0a0e9809f06b5c2de88db02f5b5cdd5b501e086c899d375ae8db88d35ac9db0e32080f883d50ad5d2d6c70a81aad19b08e7bba59303ab8e9b8902f7e98cb101e1bf87b774be87b15e000501af019598b303000901af01f0def503000601af01808956e3ed2789ff17b9990b000701af01c6dd02000501af0140fb20e5200cff07001a01af01c201020000000d832ac3098613a6befebdcd08e2f9dcb3a306b7bfd4e9ef02f6a8c9bbe101e0cbc5d78775d29eb3d935bcd3d1d7208ae5b1810ad8f790ab0a84b590af08ea96b4c703ac91dae502f8dce6ed01e284bddb74e1f5ed5b000501b2019fdae703000a01b2019fa102000601b201abe556e3ed27968317c0b50b000701b201c7e902000601b2018f20e5200d8306001a01b201bb010005049801b902000d852ac5098613a9bab0cfab08e4a6968ce506b8be909ab902f6e287aef701e0ee84b5e175e4a6f1bf35c4eee291208fdc87d70adac9ad9d0a85faaff908ebc3fca103acd3bad302f996d48b01e2a798ed74f3ed8b58000501b301a4fc8103000901b301f2ffb703000501b3018ec1d356e3ed279c8517c4830c000701b301c8af02000501b301419920e5200d8507001a01b301b8010203000801b3019d2add098613cd838aa49308f4bbcabefd06c4abd8e1b102fc93ee94ff01e48bf5a69977bd8cd78736a7b4a7c920caec97df0aeea487f50a98b9aaf108fbe6d8d903b2e8b8fb02feccf2f301e5c7dec576cb83f354000501b301e48ab903000901b301fc81bf03000601b301c7fb56e3ed27e49d17efab0b000701b301cef702000601b3019120e5200d9d06001a01b301930101000001070081000da12ae1098613d2f9eec7cf08f794bdf28106c6a8cfc2c502fd86e9fbab01e4d0f2e3cd77e19dd2d336b7eac8bd20d4d9c58b0af1c8c1d90a9bc3ea8508fec1e88d03b3ebf8d702ffc0cdaf01e68d94e976eef2af5f000501b201eecced03001101b20190f3d756e3ed27f0a117f6c70c000801b2018301000601b201a520e5200da106001a01b2018d01010000108b02000da32ae3098613d5f5a0d9ad08f8c0f7cbc306c7a78af38f02fdc0a7eec101e4f3b1c2a777f3a690b936c085d8f720d9d09be10af39adecb0a9d8989cf08ffefafe703b4add8c502fffabacd01e6afeffb7780e9cd3f9dd8a522f3ee8766001201b20189c556e3ed27f6a317fa950b000701b201d0c902000501b20142af20e5200da307001901b201108a010200000ffd02000dad2aed098613e4de9bb28308ff9f988b8d06cc9fb3e68102ffdfddaeaf01e69feb9be978cdd0c5b736e98dab9920f2a1cd8f0afbb5ef850aa4e3a7c10986d396a903b6f6b7eb03829bdce301e7ddb7d577dabde35f000501db018e948903001101db0191f6eb56e3ed2894ad188c9b0c000701db01d3a702000b01db01ad01001a01db01fc01020000120b0118051317110830021303010e00000007031a101e0d0803022f010c090201011028000a01b6010db92af9098613f6c2c89cb70987a9f2a49906d2969889bd0382b8d0e1b301e7eee3d48579ba83b89b379ab08df5218fe9d5930b85a39cb10aae82e4fd098ee4c4c503ba80f6ff0384f6ec9701e9addac178c689973f9dd8a523addba5119fafad09849ef3048dc89d02bbabab0192f9ff56e3ed28b8b918a1ef0cb2eb06c9cb03d6cb01e5c3789d36d320e5200db90af709cf0983038101e701a5694d372321150f0b07050301130feb010101ac00390101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1399,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block32 (.nil))
      24 1988 0x12c702000bfb29bb09861dc5c8cb8ce311dcf8ad87d50887ab88ec9b05f4a88f82c702d7e3d8a48901cea29baf9f6c85ddc9c1318e9ef2ef1dbbdfaba909e99fe3e3099bd0ad87088dfca8df03899ae4ad02d9fee2f501ebf6bc9b5b000601d00199adb123dfc3a712efd29909f1ab87058dd2e102d98bdf0182ddad7383f523fcfb20eff715cafd27000701d001a2d102000501d0013be71ced220bfb07001a01d001c601000509bd012e025421130d110a0f01010c0c000801d201ab02000c8729c709861de39ac0be8f11eedcd9f289088fb5e385a705fa9ef3a68302dabccbd78d01cff193e7bb6cf290bca531bfc1d5cb1dd9a7b3ad09f38d918f09a4efeac308968dd6fb038ca5a3c102dcd9f2a901ede395a75a000501d20145dee3d52483b1e31382c9dd09fba0c30592e2c502dbe5fb0183e0c173f7a924a18720eff715e0d128000701d201a5f502000601d201a31ced220c8706001a01d201aa010200001305090f1818170118140409020e0e140008038f019d02000c8d29cd09861df283bb96e511f7cef0a7a30893bb9091ed05fd9aa5b7e102dbe985b0cf01d0d8d083c96da8a9f5d731d89386f91de88bb7af09f883e7e509a9bfc9a1089a96ae89038deac38b02de87ba8301eed9c1ed5a000601b90181bee72495a981138c85bf0a809ba10595aab702dd93890184a28b74b18324b38d20eff715ebbb27000701b901a7c702000601b901c11ced220c8d06001a01b9019c01020000000c9129d109861dfbf48cfcc911fdc5d4cadf08969483c4f105ff979c98f502dcdc8196fb01d19dcdc0fd6dccbaf1a331e8c9a7ed1df1f8e4db09fba8a1c909acca88b5089cf1bdbd038eee82e702defb94bf01efa8b4f15d000601d60198d0f324a1a3951392adab0a83c2b50597858302de86bd0184cde774d7bf24bf9120eff715f2d727000701d601a8d302000601d601d51ced220c9106001a01d60193010100001104011a1814040f0404010c0c090c0201191218000701d001128702000c9729d709861e8add87d59f1286b7eafff9089a99b0d1b7068292ceaad302de88baf0bd01d28589dd8b6e82d4aad532819ad99b1e80dce8dd0a809ef89f09b199e79308a0fa94cb0390b3a2b102e0a8dc9901f09ee1b75b000601d001bbac8524b39ab3139be98d0a88bd930599ccf502dfb3cb01858fb175919924d19720eff715fdc127000701d001aaa502000501d0013cf31ced220c9707001901d0011286010200000e04010518451b0e031d01020c13000703a20111f502000c9f29df09861e9ebeaba0e71292a5b3c6f1089fcb97b7bf06868cbbecfb02dfeeb2bd9501d38f84d7f36ecaf6a1ed32a2879b831e94b7c3b50a86e7ebe709b7aee5bb08a6b0b3b30392baa1e902e290919101f1bcc7bf5b000501bc0146e9d09d24cb8edb13a8b8e50a8f8bbb059d828d02e19ab30185e6e975de9124e99f20eff7168bf928000701bc01acbd02000601bc019b1ced220c9f06001a01bc01f40102000011ed02000ca329e309861ea8aefd86cb12989c97eaad08a2a48aeac3068889b2ce8f02e0e1aea3c101d3d48295a76eef879db932b2bdbbf71e9ea4f0e10a8a8ca5cb09bab9a4cf08a98bc2e70393bde1c502e383ebcd01f28bbac360000601e90180e2a924d788ef13aee0d10a92b2cf059edcd902e28de7018692c56edfe924f5a320eff716939527000701e901adc902000601e901af1ced220ca306001a01e901ec010200001d3a0b1d15060f0501010a0000000903010201020101010c0545180a4502195c03021428000705ef01010700810000000cab29eb09861ebc90a0d29312a489e0b1a508a7d5f1d0cb068c83a090b702e2c7a5f09901d4ddfd908f6fb7a994d132d3a9fddf1eb1ffcbb90a90d5999309c0cea2f708aec1e1cf0395c4e0fd02e4eba0c501f3a9a0cb5e000601b901af86c124eefd9713bbb0a90a9980f705a291f102e3f4cf0186e9fd6fa881258dab20eff716a1cd27000701b901afe102000601b901d720e5220cab06001a01b901db01000601b901af29ef09861ec680f2b7f712aa80c4d4e108aaaee583cf068e8096f1cb02e3baa1d6c501d5a2facdc36fdbba909d32e3e09ed31ebbecf8e50a93f9d2f709c3d8e28b08b19cf1830396c8a0d902e5defb8101f3f893cf56000501b90147c698cd24faf7ab13c1d8950a9ca88b05a3ecbd02e4e883018795d96fcc8d2599af20eff716a8e928000701b901b0ed02000501b9013deb20e5220caf07001a01b901d301000601b901bd29fd09861ee8cb90dc9512bee0a3d0f308b3e5f8f69d0694f5b6c5d102e6ccd2fcdf01d794b1e4b970d9f5c0e7339d9e91e91edeabd7bf0a9fb99d9509cebdbf9108badbe6f9039a94bfdb02e8f3f7d301f68ca69d56000601b9019797f725a4e2f113d7e3cf0aa7f19105a9e9c702e7fbf90188aedb70cab725c3bd20eff716c28b27000701b901b4d702000601b901b120e5220cbd06001a01b901b701000501b9010cc12a8109861ef2bbe2c1f912c4d787f4af08b6beeca9a10696f2ada6e502e7bfcee38b01d7d9afa1ed70fe86bcb333add4b2dd1ee89984eb0aa2ddd6f909d1c7fea508bdb6f6ad039b97ffb702e9e7d28f01f6db99a10187bfcfbd48aeaa8325b0dd8513de8bbb0aab98a505abc49302e8efad0188dab770eec325cfc120eff716c9a70cb2eb06c9cb03b5e301e5c3789d3ec520e5220cc10af709cf0983038101e701a5694d372321150f0b070503011311af010101b6002d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1399,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block33 (.nil))
      26 2194 0x14a502000bab28eb09861bfffbe7999310e6b0d7c2a50bfffe99f8bf07d1b984efcb05cce5c7ebb702c5e8aca59901c3becde38f66b38aa1d12ec5e1e0df1bf6d4a0b909a7c6e09308ddfebdf707d7ddf4cf02f4d4e9fd02c7f4d1c501dfccbfcb61000601d401cac3c121f0b89711f1b5a909af9bf704ebbef102c787cf7bf2fd698eb9228cab20eff714bacd09a6a305e4c3038ce12f000601d401d71ced230bab06001a01d401a40100050ad40102151213130419181402030c0c000b0ad001ad28ed09861c84f4908c8510e9ac89d4830c828d9997b907d2e5bec98d05cde4839c8102c6a1ea98af01c3e18cc1e966c592dfb72ecdfcf1991bfbcaf78f09a998fd8508dfc3ddc107d98bbca902f596c9eb02c8aebee301dff3f98d5c000601c101d68cc721f6b5a111f4c99f09b0efc104ecac9702c7c1a97c88eb698eb92292ad20eff714be9b09a7f505e4c3038da72f000601c101e11ced230bad06001a01c1019d01010000148b02000bb328f309861c93dd8ae4db10f29ea0899d0c88ba96f4a707d6eaebd5d305d0dfb5addf02c7cea3f1f101c4c8c8ddf766fbac98e92ee6cea2c71c8aaefb9109ae8fd3db08e493bc9f07dd9493b702f6dbe9b502c9dc86bd01e0eaa5d366000501c10141f8e7d92288acbf11fe858109b5ea9f04eef48902c8eeb77ccab5698eb922a4b320eff714c98509aceb05e4c3038ef930000501c10138ff1ced230bb307001901c101148a02000505fe01e702000bbf28ff09861cb1af809687118482ccf3d10c959492ae8307def5c5eedf05d6d699d19b02caa797a4f501c697c1969367e7df8bcd2f97f185a31ca7f7839509b7fd818708edb2f9db07e5a5c1d302f9e6a8c902ccb795f101e2d6fedf60000601be01be9dfd22ac9afb1290fcc509bfdfdb04f483ed02cbc8d37dcdc9698eb922c8bf20eff714ded909b6d705e4c303929d2f000601be01bb1ced230bbf06001a01be01e601020000000bc9298909861cca88ccd4c11192ebc7cca70c9fdf8ec8e507e5d3e6aea905dbcec2c48d02ccc6cce4e301c7c3faefd568c289c0cb2fc0f8d7c51cc0c8b4c309c09891c108f58d97cd07ec89a89502fcaf87ef02ced8b88701e49c9ea963000501be0142f88b9b22ca8cad12a0e09309c881cd04f8a6ab02cde9957ebaef698eb922e6c920eff714f0df09bef105e4c30394fb30000601be01ed1ced230bc906001a01be01c9010006069001cb298b09861ccf80f5c7b31195e6f9de850ca1ee8de7df07e780a087eb05dcccfdf4d702cd808ad7f901c7e6b9ceaf68d491feb12fc993e7ff1cc5bf8b9909c1eaaeb308f6d2b79707edb6efef02fcf0e7dd02cf92a5a501e4c3d7eb5c000601c10183d4a122d089b712a3f48909c9d59704f993d102cea2ef7ed0dd698eb922eccb20eff714f4ad09c0c305e4c30395c12f000501c10139f71ced230bcb07001a01c101c30101000013b902000bcf298f09861cd8f1c7ad97119bddde81c10ca68c8ca5d307e9d993baef05dec9f4d5eb02cdf386bea501c8abb78be368f8a2f9fd2fd9ca88f31ccfacb8c509c58ee89708f9dcf6ab07f091ffa302fdf4a7b902d085ffe101e592caef66000601c1019ae6ad22dc83cb12aa9bf509ccfcab04faee9d02cf96a37efcb9698eb922f8cf20eff714fbc909c3e705e4c30396cd2f000601c1018b1ced230bcf06001a01c101b80102000013b302000bd1299109861cdde9f0a089119ed990939f0ca89b8bc4cd07eb85cd94b105dfc8b086b502ceacc4b1bb01c8cdf5eabd698aabb7e32fe1e599ad1cd4a38f9b09c6e1858908fba295f507f1bfc6fd02feb687a702d0bfecff01e5ba84b166000601d001a6afb322e280d512adafeb09cecff504fbdbc302cfcffd7f92a7698eb922fed120eff714ff9709c5b905e4c30397932f000601d001951ced230bd106001a01d001b201020000110b08041260280b080e000b03aa01d5299509861ce7dac285ed11a4cff4b6db0cacb98a82c107eddec0c7b505e1c5a6e7c902cf9fc097e701c992f3a7f169aebcb3af2ff29bbaa11cde90bcc709ca85beed08feacd58907f49ad6b102ffb9c78302d1b3c7bb01e688f7b55c000601be01bdc1bf22edfae912b3d7d709d1f78904fdb68f02d0c3b17fbe83699fff238ad520eff71586b309c8dd05e4c303989f2f000601be01a91ced230bd506001a01be01a7010005058c010bdb299b09861cf6c3bcdec311adc28aebf50cb2e687dfaf07f1e3edd3fb05e4c0d8f9a702d0cbf9f1a901c9faafc3ff69e4d5ece1308aecebcf1cecf4c0c909cefc95c30982fcb3e707f8a3adbf0380fee6cd02d2e18f9501e6ffa3fb5d000501e60143e09cd122fff28712bd93b909d6f1e704fffe8102d1f0bf7fffcd69d691239cdb20eff715919d09cdd305e4c30399f130000501e7013ac71ced230bdb07001901e7011397010100000b01110a170b1a0b19180d0505020e0000001a050202190c0705180b0d0b0805180c0c29000d01e701e729a709861d9495b28fef11bfa6b7d6a907f9eec7ed8705eab7bd9ce302d3a4eda4ad01cbc9a7fc9b6ad188dfc530bc8fceab1d8abcc8cd09d8e9c2ef098c9bf1a30880b4dbdb038489a5e102d5bc9ec901e8ebfd8756000601e701a5d2f523a3e0c312d08afd09e0e7a305858de502d4cadb018182e16ac2b523c0e720eff715a6f109d7bf05e4c3039d9501c9fb69e53b831ced220be73c001a01e701f701010000081a0414602d032d030d070202010e00000009100203180837060101010f210c07040101122a000a01c0010bf329b309861db1e7a7c19b11d18ae4c0dd0881f9a2869305f0aea1c09f02d5fde0d7b101cd98a0b4b76bbdbbd2a930edb2b1871da884d0d109e2d6f09b0995bbaedf0888c689f7038793e4f502d897adfd01ead8d6930187bfcfbd44eb899923c7ceff12e382c109eadcdf058a9dc902d7a4f7018285f572b6fd23e4f320eff715bcc50cb2eb06c9cb03a0b901e5c3789d3bbf1ced220bf30af709cf0983038101e701a5694d372321150f0b070503011312d9010101b6002b0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1399,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 192 0x108d0200050601ff0100051e01ed021f25041809082a0d060204010406011100071e01eb0100051e01dd020301160911060615080205230d03150110050200000fd31900052501cb020802090501010f0914190330180903050501010114050fc9020300000fc32000050601bb0100050601a501000506019d010005060199010005060197020100000f890700050601fd0100050601f10100050601e7020100000ed70208070c240f0915150618160101010e050ed502031c00430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1399,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block35 (.nil))
      36 214 0x11f7021a0701250421170512021a1303010e0511f51500055a01ef0100052f01df021002785f310f041406040a0511dd02120603191817010b0a0e0d0710010d040701120504000011d52a00050601b90100050601b30100051f01a70204090619180c0507160101230d190e0511a50203000011a31a000506019b01000506019101000506018d0201000011810700050601f10100050601cf0100050601c50100050601bf0100050601bb01000506019502010000109102160303140418302306070c07030101011005108f02031e00450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1399,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block36 (.nil))
      35 276 0x14b502120419010c1b0206010f03061d140e0514b11500052101a70201000014a102120304014604060f02010611160315041005149f02030000148f2200050601e90100050601cd0100050601c70100050601bb0100050601b50201000013ab020e05060118061220070207180c0b010e0a01120513a902030000139b2400053801fb020f030407120243023f01060203010e1100051c01dd021301063018110402160911010b01010801010101140502000012c91d00053a01ad020b0401141e060e18030118111f010e0512ab1400051b019f02090414041206770f0a041418020a0c011005129d02030000129702010000128902410601061210060227020718270603011005128702033900450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1399,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block34 (.nil))
      17 1389 0x15b702000b8128c109861b989d8cacb910a891bacdef0bd3c3a9eebd07b593c997e105b885e8efa503f196b8cfbf02bcb198b2cb02aaa788afd901bdeaa89ead63b7d88ff32d99a8879d1b8f9884ab09858881b908bdd0a6e507bba192ed02e9f08cf702beb5dbcf01d99087e162d8e0cf3fd7c5c320f2f5c511af92fb098cc0e504d9c7d302bdcbed78a7f769eecf218e8120eff713eee70983e905e4c30381a301a1000601e001851ced250b8106001a01e001b601020000024808030107041624030701010101021016000903ba01158302000b8f28cf09861bbae7aad0d710bcf199ca810be2aca4c79307becadd8aaf05befb88c3ab03f68ee1c2b102bfc3c9d8e501bfdbdfb5a364b693c0bd2dd2e5fab31bb1d6e3850990c7cbd708c8b583eb07c4e088e302edbcabf902c1cad8a101dba49aaf63d6a3a140a8c4ed219ce18b11c59eb5099889eb04dfc4dd02c0dfe379c0f96af5a121b88f20eff7148889098fa705e4c303858d019b000601de01cb1ced240b8f06001901de0115820102000001030c0d160218090f082802120101031017000806d801f502000b9328d309861bc4d7fcb6bb10c2e7fdedbd0be6caa3858707c1a3d0bdb305c0f7ffa4bf03f7c3b6acad02c0b6c5bf9101c0a0dcf2d764daa4bc892de39c9ba71bbbc490b10993ec85bb08cbbfc2ff07c7bb989702eebfebd502c2beb2dd01dbf38db363fa91dd40bfd6f921a8db9f11cbc6a1099bb0ff04e19fa902c1d39779ecd56b9bdd21c49320eff7148fa50992cb0194000501d9019901000601d901df1ced240b9306001a01d901f401020000040134100d0a01043c0a01020c12000501010601e3019528d509861bc9d0a5a9ad10c5e3afff9b0be8d9a2a48107c2d08a96f505c1f6bad58903f89de0e1ab02c0f083b2a701c0c39bd1b164ecacf9ef2debb7abe11bc0bae7870995bea2ad08cd84e2c907c8e8dff102ef81cbc302c2f89ffb01dc9ac6f5648c88fb40cb9fff21aed8a911ceda97099d84c904e28ccf02c28cf17a82c36baefb21ca9520eff71492f309949d05e4c30386df0196000601e301e91ced240b9506001a01e301ed0101000004010403010113030218144c30151b140302121800050901010700810400050396010b9928d909861bd3c0f78f9110cbda94a2d70becf7a0e1f507c5a8fdc9f905c3f3b1b69d03f9d2b5cba702c1e2ff98d301c188998ee56590bdf5bb2dfbedccd51bcaa894b30998e2dc9108d08fa1dd07cbc3efa502f0858b9f02c3ebfab701dce9b9f964aff7b740e2b28b21bad2bd11d5828309a0abdd04e3e79b02c380a57aae9f6bd5b721d69920eff7149a8f0997c105e4c30387eb0197000501c40137fd1ced240b9907001a01c401df01010000000b9f28df09861be2a9f1e7e710d4ccaad7f10bf3a49ebee307c9aeaad6bf05c6eee3c7fb03fbe1b4eaa102c38fb8f29501c1efd5aaf365c6d7aeed2e94befe831bd98c98b5099dd9b2e708d4df80bb07cfccc6b302f1caaae902c599c29101dddfe6bf69000601d301858d9d21ccc9db11debde509a5a6bb04e6af8d02c4adb37aefe96c8f9121e89f20eff714a4f9099cb705e4c30389bd2f000601d3019b1ced240b9f06001a01d301cb010100000c0e1c120e051f37070b0a10000701c60114b102000ba728e709861bf68b95b3af10e0b9f39ee90bfbe09bbacb07cee091bcc705cae8d18aa302c4f5b0beed01c2f9d0a5db668ef9a6852eb5abbfeb1bece6f38d09a4a2a6af08daf3fee307d582e59b02f3d1aaa102c780f78901defdccc70187bfcfbd41b3b1b521e4be8311eb8dbd09abf4e304e9e4a502c6949b7bc7a16cdc892280a720eff714b3b109a2ff05e4c3038bd501c9fb69e538c31ced230ba70af709cf0983038101e701a5694d372321150f0b070503011314b0010201bf001b0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1399,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 232 0x108d0200050601ff0100052f01ef020c01130524010b600413450301010e050fed02060402301913040921030d0e01010e050400000feb2a00051c01dd020901020129051a0e0a390c0201010e050200000fd31700052301cb020b011503171817010118110601050c02020412050fc91800052d01c30100050601bb0100050601a501000521019f026b0c010b0a02240d150101311007010110050f9d020300000f991c0005060197020100000f890700050601fd0100050601f10100050601e9020100000ed702110101194818301502011001044b05060d0112050ed502032000430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1399,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block39 (.nil))
      36 264 0x11f902070d0f02242e02042c090a0104010e0511f51500056001ef0100053501df02220704030414170118150318150201080d010102140511dd020b010e0a1804041d3b02070d02010e0504000011d73000050601bb0100050601b30100051f01a70216031908281104170b100103080e0e0511a51400052301a301000523019d025c040619110f020601180e0a0c04060101011205119b0203000011911e000506018d0201000011830700050601f10100050601cf0100050601c50100050601bf0100050601bb0201000010970203040a3e0f02072c030b060302040e051095020300001091026f021b0418180805040718180c04010402021205108f02033900450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1399,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block40 (.nil))
      35 303 0x14b5021919060d0a09101001060118180904040701120514b10203000014a90201000014a30215031107182d03161117030502010e0514a1020947050231030c0702010a05149f02050000148f4d00050601eb0100050601cd0100050601c70100050601bd0100050601b70201000013ab02380e220813070c0101010a0513a902030000139b1c0005018901fb02202f010d1605050201160e0c03060f01101300051a01dd02090701100e1218130203122007010c010101120502000012cb0278181701181502010a0b0317011203010201120512c93200051d01ad0215010218080808180b0c01180a0e030d0801120512ab18000517019f020c021b36062447660b0502020c05129d0203000012970201000012890217410c080804330e07010a05128702032f00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block38 (.cons rankEight1155Head1231component_07Block37 (.cons rankEight1155Head1231component_07Block41 (.nil))))
      15 242 0x15bb020007019d012f0217020a070401010c040918020e0206011213000a019701080b141e0a1812181809050208010e0009019701f30210260247012d06070703010101020e110008019901e5027701301f0a05020d0a01181503010e0514e302151b0d0b130512030314031e13012300050186010501001e01860115b902010000158702660f561f05010e0a120402010c0515851900051901f90204010d0d390805020e22021401020e0514f51400051b01f1020f0304021f200a0a0b01020c0c2a0601100514ef1600051901e302240c230307020d0909140c0403040e0514e10203000014cf02011c001b0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1381,1,true⟩],1761,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 1661 0xdf12b9f0986099dd38d91f306e2c5bceaff0389f184b0d101ecaa9c9d977be5ada1c938a2b7bde721e1baf1f10ba0bea5fb0ac7c6e9bf38000601a501c2c2a39501f0f9d2b909000601a501ae858322b5f9bf11c6debb0b000d01a50195e49556e3ed29e0f11986f70c000701a501ca9102000b01a501f101001a01a501c70100050da0010df72ba5098609a1d1e69bc506e5bbfe9499038b9ba2899701ed90ae85c17c9aedb9df38bae0a5f121f086c9f70ba5acedfd0acc8ef9d937000601bc01c484fdf301f1e1e3ef09000601bc01c9edb522c4e9d911cea9bd0b000e01bc01a4f356e3ed29f2f71991e10b000701bc01cbd702000b01bc01f701001a01bc01bf0100050489010d051f081f06022c1a03010c0c00070acd010fbb02000dfb2ba9098609a4a6a1ccd106e7b5d4afd5038c8ce0c49b01edd4b9f5dd7cbec2f4c338cafbc0cd21f9e3d9fb0ba8cbf3a90acf94af953b000701a80186e58701f2a79a9308000601a801dcb38122cedf9511d3b0e90b000e01a801d08756e3ed29fefb1998fd0b000701a801ccdb02000b01a801fb01001a01a801ba01000503f901b902000dfd2bab098609a5d0bfa59706e8b2bfbdb3038cc5bfe1dd01edf6bfedeb7cd0add1f538d3898dfb21fed2a1fd0baa9bb5ff0ad0d789f33a000601a501c5c7d8d101f2c9f5a509000501a50140e5d5e722d3d9f311d5f4bf0c000d01a50196e5d156e3ed2a84fd199ccb0c000701a501cd9d02000a01a5010dfd02001a01a501b801000603f701892bb7098609adcdf1b8bb06ee9fc28fe7038f99fb92e901efc2e3bebf7dbbae82a13983dade8f229be9d2890bb3f8c6830ad9e7aaa736000601ac01c8cd8e8d01f49a989109000601ac019da6cb22f1baa711e58ac30b000d01ac0197e78d56e3ed2aa98919b29f0c000601ac0103d0a903000b01ac018901001a01ac01a901010000010700810f9f02000e932bc1098609b4a185f39906f38fd9d4bd0391b5d7a6b301f0ed8197857e94c3d59b39ac9ee0f522b492ba930bbc8693b10ae1b4effd07a8a3a78103cb91cfff01f5c7dfeb0185e0bcb741cbd4c9238a9ffd11f1dcf164000d01a60198d2ff56e3ed2ac79309001701a6019301001a01a6019e010200000f9102000e9f2bcd098606f8fcdca6f103948a92d7bf01f2b9a4e7d97effc485c739dcf0b18922d1a9ea9f0bc5e3a3b50aeac590b109d3f88db303ce9785bb039bfdaf9101c689f08770ade9f952001901a30199d4bb56e3ed2aeb9f09001701a3019f01001a01a3019001000602c401a72bd5098606fcf088dde90395ed8fcdc701f3c1bcc8917fc6eefb8f39fda6e6c122e4e48aa70bcca1ae8d0af0cffba909d9aeac9b03d09ad3e3039de4e48901c6f991cf70ecf8b148001901a1019aaae356e3ed2b83a709001501a1011e0ea703001901a1010f87010100000ef702000eb72be509860399b389b9d701f5d1ec89810180d5c4e69f3abe93d1b1238bd8cab70bd99dc3bd0afce5d19909e49ae9eb03d4a1f0b303a1b3cdf901c8d7d4df71eb95a14e00190198019bd7b356e3ed2bb3b70900150198011d0eb703001a019801f601020000000ec52bf3098601f7c095d1e30181d2aff3fd3af6f2eef323addec2c50be4ca96970b87b8ccab09edd9dfe103d7e899b903a4c8cacb01ca9aafbd72d9cec344001901c4019ceeb956e3ed2bddc509001701c401c501001a01c401e7010100000924181b081f09090407040405010e0000001320100811190202022a06050c0601011028000a03e8010ecb2bf9098601f8a6a7ba8d018287f08c933b8f9bd6fd23bcaa9acb0be9b8de990b8c80dcc509f1e2b6ef03d9aaf49703a5f692a501caede8d37388f9ad3e001a019201af9756e3ed2befcb0800150192011c0ecb03001a019201e1010006019201cf2bfd09860182abc5c6f73b9fb6f1d923c687aacf0becd7e3c50b8f86928109f4bdc6a303daacdbab03a6e9ece101cba5b9b773a8c0c937001a018c01daab56e3ed2bfbcf080011018c0135f920af1b0ecf07001a018c01dd01010000000ed12bff09863ba7c4bf8723caf5f2d10beea7a69b0b90c8ecdf09f5eb8dfd03daedcef503a7a3d9ff01cbc1a1e973b8a4973eb5c6ef1cafcee11182fc8708f5aed90486e6d702b7a481019deff556e3ed2c81d113bca30cb2eb06bee102f9cf01e2c976d743a920af1a0ed10ae509cf0983038101e701a5694d372321150f0b07050301130edb0101000004030201010101180f090c05076c0b01051315031801160000000c07293103020c0d1018020104020e01ba003c0101000100
      (by decide) ⟨880, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1381,1,true⟩],1637,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block43 (.nil))
      30 2506 0x1070081119b02000ce52a9309861f97aec0cff712dae8d9fce108c0c6eedbcf069ea2f3a9cb02eaecfa9ec501d9dafcc5c37284fe989d33eaff96d31f8cffc0e50aaeffeaf709dd899a8b08d5eb8181039f8388d902f1f980ab01ddfbe6cd71988e813eb5c6ef23c9b3f96b000901b801e6fc02000607920189fdd956e3ed26bbe5178aa30c000701b801bfcf02000501b8013ff920af210ce507001901b801119a02000501b801f702000cf92aa709861fc890abfed312f889e798e508cded97d18b06a883a2b2f702efa4b2c5d901dcafb7f6cf73b7a9be9134bc879c9f1fbdd190f90abf9b85d309eca4a5b708e3b2ce8503a48c8cbd02f6bbc4d701e0d6f68172c98f855e000501b80185b4e503000901b801eebeb303000501b8018bd5bd56e3ed26f7f917aeaf0c0008149c018b01000601b801dd20af210cf906001a01b801f601000501b801ed02000cff2aad09861fd6e0f2ccd51380edab94b308d1ebf0dadd06aaf9e3dc9102f0ced09e9f01dd95c9def973ece9d6a734d4b084a91fcc9ce8ff0ac489cdd509f0ecb5d108e7bba59303a5cee79b02f7e98cb101e1bf87b772fe9c935e000501b8019598b303000901b801f0def503000601b801969b56e3ed2789ff17b9990b000701b801c6dd02000501b80140fb20af210cff07001a01b801ec01000501b801e702000d832ab109861fe0c1a1d6811386daade6e708d4c0ac8be906acf3b9f7cd02f1c08ed9a301ddd9d5cf957490bf918b34e4cb9f851fd5f9f9830ac7a8d38109f3f1eb8d08ea96b4c703a6d0ceaf02f8dce6ed01e284bddb73a1cfc75e000501b8019fdae703000a01b8019fa102000601b801c1af56e3ed27968317c0b50b000701b801c7e902000601b8018f20af210d8306001a01b801e601000501b801e302000d852ab309861fe5b1b99ad71389d0ef908108d5eac9e4af06adf0a585ab02f1f8edf6e501ddfbdbc7a374a2a9eebd34ecd8ecb31fdae8c1850ac8f895d709f5b4c5eb08ebc3fca103a791c1f902f996d48b01e2a798ed73b3a9a15e000501b201a4fc8103000901b201f2ffb703000501b2018cd6f956e3ed279c8517c4830c000701b201c8af02000501b201419920af210d8507001a01b201e201000501b201bd02000d9d2acb098613acdefefeb908e5e5ae8af706b9caaaaa9302f7a1e4d8fd01e194a2e8cb75f8aacf9535cdfc8cdb209597a19d0adcb2b5df0a87d586d308fbe6d8d903ad9cacf102feccf2f301e5c7dec57587ddd958000501b201e48ab903001101b2018ed9f156e3ed27e49d17efab0c000701b201cef702000b01b2019d01001a01b201bc01000504bd01b702000da12acf098613b2cc81d0ed08e8b9e9bc8306bbc480c5cf02f893a3948101e1d8aed8e7769c8089f935de97a7b7209ef4b1a10adfd1bb8b0a8adabc8f08fec1e88d03ae9e948502ffc0cdaf01e68d94e975ab918d58000501d901eecced03001201d901858556e3ed27f0a117f6c70b000801d9018301000b01d901a101001a01d901b601020000640f0510200e04060c0c301008010e000000480a20061206090a04011e120a0f0e26000b04c101a32ad1098613b5c2c2fa8708e9e48794c906bcc0ebd3ad02f8cc82b1c301e1fab4d0f576adeae7ab35e6a4f4e520a3e2f9a30ae1a0fde10a8c9d96ed08ffefafe703aedf87cf02fffabacd01e6afeffb75bceae73eb5c6ef22f3ee875c001101b2018f9acf56e3ed27f6a317fa950c000701b201d0c902000b01b201a301001a01b201b30101000010a502000dad2adb098613c49389c88908f0b79bcfa706c1b183988302fae7dec58d01e3a4d2a9bb778780baa5368ee8f7cb20bc8be1ad0ae9aecb8f0a93eadcc30986d396a903b1a3c9c103829bdce301e7ddb7d57695aba95e000501b2018dacc303001101b2019086c156e3ed2894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201a401020000109302000db92ae7098613d5da91bfa508f8b4cde2cb06c79e85eab702fdbc99f69901e4f0f5fa8f77f280ead136bfbac7df20d9a391b90af38bdb930a9cfafcf7098ee4c4c503b4a8fefd0384f6ec9701e9addac176ffc5c55e000501dd01ab8cf703001201dd0187fd56e3ed28b8b918a1ef0b000701dd01bbd902000b01dd01b901001a01dd019201020000180512071805130c0801033003090b0210000000050e0a04270a081b020118170403060d102a000a08ac010dbb2ae9098613d8d0d2e8bf08f9deebbb9106c89af0f89502fdf4f993db01e592fbf29d7883ebc88336c7c8958d20de91d9bb0af4db9de90a9ebdd7d50990928c9f03b4e9f2c70385b0d9b501e9d0b5d377919f9f3eb5c6ef21b087d51182fc8761000d01af01919dc756e3ed28bebb18a5bd0c000701af01bc9b02000b01af01bb01001a01af018f01010000000dc52af3098613e7a199b6c10980b1fff5ef06cd8b88bceb038090d5a7a501e6bd99cae378dd819afd36f08c97f320f6bac1c50afce8eb970aa68b9dab0996f5f2e103b7aeb4b90387d1fbcb01eafdfdad77e9dfe13ee287bf21c8edab118f8dd767000e01b60189b956e3ed28dcc518b7c30b000701b601bee502000b01b601c501001901b601108101010000010700810ff702000dcd2afb098613f2fb9edba90985daf6d88706d0feb4f3e30381f3d29dad01e7c5b1ab9b79a4ac90c53790c2cdab2189f4e1cd0b83a6f5ef0aac9688a3099cac91c903b9b282e10389b9b0c301ec88e9f578b0c6c93f8792d721dcd8a311999caf6f000d01b20192dfe156e3ed28f4cd18c5fb0c000701b201c0ed02000b01b201cd01001a01b201f601000501b201ef02000dd32b81098613fbdee2d6f70989d9cfe1d906d3f4f69cfd03839deff5f301e8abc393c579d9eca8db37a8ebb5b52198c0b9d30b8895bdf10ab0de98bd09a0b4e8d703baf4ddbf038ae6f89d01ecf0fbab78e5d3d73fa2fb8921ebc8bd11a0e7b164000e01b201a0bf56e3ed2986d318d0e50b000701b201c2b302000b01b201d301001a01b201ee01000501b201e702000dd92b8709861484c2a6d2c5098dd8a8ebab06d6ebb7c6970384c88dceb901e991d4fbef7a8facc0f137c1949dbf21a78c91d90b8d8485f30ab5a6a8d709a4bdbfe503bcb7b89d038c94bff701edd98ce1799ae0e53fbee3bb21fab8d711a8b2b364000d01ad0193e19d56e3ed2998d918dbcf0c000701ad01c3f902000901ad01200dd903001a01ad01e6010200000fdf02000ddf2b8d0986148da5eace930991d781f4fd06d9e1f8efb10385f2aba6ff01e9f7e6e4997ac4ecd98737d9bd85c921b5d7e9df0b91f2cdf50ab9eeb8f107a8a3a78103bdfa92fb01eec19e9779cfedf33fdacbed2289a8f111affdb508f5aed90486e6d702b7a4810194a1fb56e3ed29aadf18e6b90cb2eb06bee103c5bf01e2c976d735f920af1f0ddf0ae509cf0983038101e701a5694d372321150f0b07050301130fde010201b000390101000100
      (by decide) ⟨818, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1381,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block44 (.nil))
      32 2553 0x12d102000c8d29bb09861dc0e6b582af11da8a9fe7e9088684d4a3c705f3ae8acda302d7ac9c8bed01ce80f7a0db6bf4a68b853186a8caeb1db6fee08d09e7d4f5af099a9281e3089a96ae890388dbaba102de87ba8301ebd0b3c75b000601bc0181bee723d9e183138c85bf0a809ba1058ce9a502dd93890182c8a174b18324b38d20b9e515ebbb27000701bc01a7c702000601bc01c120af220c8d06001a01bc01d001000501bc01c702000c9129bf09861dcac6e48bdb11dff7a2ba9d0888d98fd4d305f5a7e0e8df02d89ddac6f101cec58390f76c97fbc5e93196c3e5c71dc0dbf09109eaf3fadb099d97b79f089cf1bdbd0389dd92b502defb94bf01ec9ea4d35a000601bc0198d0f323e5c7bf1392adab0a83c2b5058ec18902de86bd0182f3b574d7bf24bf9120b9e515f2d727000701bc01a8d302000601bc01d520af220c9106001a01bc01c601000501bc01b902000c9729c509861dd997aad9dd11e8dae6b5eb088cd7e8dea505f89ea291f902d9c7f89fb701cfab94f9a16ccdbbddff31aeeccdd11dcfa7c89709efe2c2dd09a1dfc7b908a0fa94cb038b9fed9302e0a8dc9901ed938ea55a000601bc01bbac8523f7a199139be98d0a88bd93059184df02dfb3cb0183b4936df3c524d19720b9e515fdc127000701bc01aaa502000501bc013cf320af220c9707001a01bc01b80102000012a702000c9f29cd09861decd888ecb511f4b4ebdad3089280dfc0bd05fc91cec8f102dbaaf595bf01d0b3acd9d96d94e6d3c731cfa383891de2e1e89f09f6a0cdb509a7eab2b108a6b0b3b3038da3bbbb02e290919101eeaef0bd60000501e50146e9d09d248eee9113a8b8e50a8f8bbb0594b4a702e19ab301848abb6ebbdd24e99f20b9e5168bf928000701e501acbd02000601e5019b20af220c9f06001a01e501a60102000010053318090e250b010d020103030201100000001d010d021b180c0507182b0518010e28000a108f010ca329d109861df6b8b7f5e111faa1eead870894d59af1c905fe8ba4e4ad02dc9cb3d0c301d0f7b8c9f56db8bc8eab31dfbe9de51decbef8a309f9bfd2e109aaefe7ed08a98bc2e7038ea5a2cf02e383ebcd01eefce1c957000601bc0180e2a9249ad4cd13aee0d10a92b2cf05968c8b02e28de70184b5cf6edfe924f5a320b9e516939527000701bc01adc902000601bc01af20af220ca306001a01bc019d01010000128d02000cab29d909861e89f99688b91285fbf3d1ef0899fe91d3e10681fed19ba502ddffb0c6cb01d1ffd0aaad6dffe783f331fff4d39d1dfff998ab09fffdddb909b0fad2e508aec1e1cf0390a8f0f702e4eba0c501f098c3e160000601bd01af86c124b2a1c513bbb0a90a9980f70599bbd302e3f4cf01858bf76fa881258dab20b9e516a1cd27000701bd01afe102000601bd01d720af220cab06001a01bd018c01000a08da01af29dd09861e93d9c591e5128be8f6a4a3089cd2cd84ed0683f8a7b6e102def0ef81cf01d2c3dc9ac96ea3bcbed732908fedf91e89d6a8af0a839ce2e509b48088a108b19cf1830391aad88b02e5defb8101f0e6b4ed56000501bc0147c698cd24be888113c1d8950a9ca88b059b93b702e4e8830185b78b6fcc8d2599af20b9e516a8e928000701bc01b0ed02000501bc013deb20af220caf07001901bc0112830101000011e702000cbd29eb09861eb5eae9f2bf12a0a6bfc4d908a5fa9cf0d7068ae29596f302e1fe89d09d01d4b285e3ab6fa0a7ccb532c8ef8bbb1eabdca0bd0a8ec9b5bf09bed383b308badbe6f90394f1819102e8f3f7d301f2f780d761000601bc019797f724e7aed313d7e3cf0aa7f19105a186d502e7fbf90186ce9170cab725c3bd20b9e516c28b27000701bc01b4d702000601bc01b120af220cbd06001a01bc01e601000501bc01df02000cc129ef09861ebfcb98fbeb12a693c2978d08a8ced8a1e3068cdbebb2af02e2efc88ba101d4f691d3c76fc3fd879932d98aa6971eb5b9b0c10a91e8baeb09c1d8b8ef08bdb6f6ad0395f2e8a502e9e7d28f01f3c4f1e35a000601b701aeaa8324f3958f13de8bbb0aab98a50f000501b701e8efad0186f9a570eec325cfc120b9e516c9a713000701b701b5e302000601b701c520af220cc106001a01b701de01000501b701d302000cc729f509861ece9bdfc9ed12aef78692db08accdb1abb5068fd2acdbc902e499e5e3e701d5dca3bbf16ff9bd9faf32f1b38ea11ec48588c70a96d782ed09c6a0c98946000701b701b5c38301f4b9dbb508000601b701d185952584eee913e7c79d0ab093830f000601b7019cbb0187ba8371a4d525e1c720b9e516d49112000801b701b501000601b701e320af210cc706001a01b701d201000501b701cf02000cc929f709861ed38bf78ec312b1edc7bbf508adf7cf83fb0690cf97e9a702e4d2c581a901d5fea9b3ff708ba7fce132f9c0dbcf1ec8f3d0c90a98a6c5c309c7e3a3e746000601b70197f6b6cd01f4e0d3fb09000601b701dcce9b258ae28713eadb930ab1e6cd0f000501b701ead6950187cfcd71b6db25e7c920b9e516d7df13000701b701b7fb02000501b7013eed20af210cc907001a01b701ce0102000011c702000ccd29fb09861edceca697ef12b7daca8ea908b0cc8ab5870692c8ee84e302e5c483bcad01d6c2b5a49b70aefdb7c53389dbf6ab1ed2d0e0cd0a9bc5caef09cae8d9a34c000601b80198f89de101f5aec5870185e0bcb748f3e0a72596c8c313f182ff0ab58de105d6a9ad02ebc9c90187fae171dae725f3cd20b9e516defb36000701b801b98702000601b8018120af210ccd06001a01b801c60102000001070081000cd32a8109861eebbcece5f112c0be8e89f708b4cae3bed90695bfafadfd02e6eea194f301d7a8c78cc570e4bdcfdb33a284deb51ee19cb8d30aa0b492f109cfb0e9bd4d000701b401baf8bf03000601b401aff4d89b04000901b401b1e1ab03000a01b401b2bd0188bbbf79d29d56e3ed2685d316e9e512000701b401bad902000601b4019f20af210cd306001a01b401bb01010000000cd52a8309861ef0ad84aac712c3b4cfb39108b5f581979f0696bc9abbdb02e7a780b2b501d7cacd84d370f6a8ad8d33aa92abe31ee68b80d50aa283d5c709d0f3c49b49000601cd019afbec8904000601cd01b090c0cd04000901cd01b5a6bd03000901cd0199f39b0188d18979e5bb56e3ed268bd516edb313000701cd01bb9f02000601cd01a920af210cd506001a01cd01b7010100000c08180c0c0c0c170a22020306130e14000701bc0111ad02000cdb2a8909861efefdcaf8c912cc9893aedf08b9f3daa0f10699b2dbe4f502e8d19e8afb01d8b0deecfd71abe8c5a333c2bb93ed1ef4d6d8db0aa6f29dc909d5bbd4b507a8a3a781039cbec6e702b88be2ab019dca9689558eeca32ccae9bd16bff5f30c94b48505d6a9ad039bb5b5018991e77a9f9556e3ed269ddb16f89d0cb2eb06bee103bcf101e2c976d73fc720af210cdb0ae509cf0983038101e701a5694d372321150f0b070503011311ac010201b5003b0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1381,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block45 (.nil))
      26 2179 0x1b080b02230a2004020118180c010802010112000000052c030109220515130701150323000d07e601b328e109861be5ae91f09110d6b5a4a9d70bf4cad0e6f507ca989c92f905c7bcb6e39d02c3b2dedbd301c284ec83e565d1e3a0bb2e99c4b1d51bdc8fb7b3099edabd9108d5d88edd07dd9493b702f1f2da9f02c9dc86bd01ddf882f95c000501be0141f8e7d921d09fbd11fe858109b5ea9f04e6f29b02c8eeb77afd9f67e1ab22a4b320b9e514c98509aceb05e4c3038ef930000501be0138ff1ced230bb307001a01be01c901000601be01bf28ed09861c82cf9f8c9510e7fcaca0f30c818fd6bc8907d295cea69d05cda9b9b5d102c6879a8cdf01c3d18fd4b966bce3d0e72eca9681e91bf9a6e7bf09a8b7cd9508dee8af9107e5a5c1d302f4f88fdb02ccb795f101dfe1d69d5c000601be01be9dfd21f3d2f11290fcc509bfdfdb04ebf9c702cbc8d37bfedb67e1ab22c8bf20b9e514ded909b6d705e4c303929d2f000601be01bb1ced230bbf06001a01be01a301000601be01c928f709861c9b8094e3c310f6ccf2eef50c8bc99b98af07d8e8e2e0fb05d299d0faa702c8a2f6a0a901c4fbadacff6795f9a3e12ef2da84cf1c91cfcfc909b0c59ac308e6b5f4e707ec89a89502f7bcd1cd02ced8b88701e1a4b0fb5c000501be0142f88b9b2291938712a0e09309c881cd04f0958102cde9957ceacd6fa38722e6c920b9e514f0df27000701be0194fb01c9fb69e539ed1ced230bc90e001901be01148501010000000bcb28f909861c9ff0aca89910f9c3b4988f0c8dd4dc919d07da9380b9c105d396bc888502c8dbd5bdeb01c59db3a58d67a7e481932efae7d1fd1c96be97cb09b294dd9908e7f8cfc507edb6efef02f7fdc59702cf92a5a501e1cba9c164000601d60183d4a1229786a512a3f48909c9d59704f180f302cea2ef7d80976fb6a522eccb20b9e514f4ad26000701d60195c102000501d60139f71ced230bcb07001a01d601ff0101000001250e091e04040117011316050313000c01d601cf28fd09861ca9d0dbb1c510ffb0b6eac30c91ebde82f907dce7bbeacd05d59092a3c102c9cd93f8ef01c5e1bf95a967cbb9bbf72f8b82ecd91ca09ba7cf09b5b3e2c508eafe858107f091ffa302f8ffacab02d085ffe101e2999acd5c000601d6019ae6ad22a2ece112aa9bf509ccfcab04f2d8d702cf96a37dabab6fdce122f8cf20b9e514fbc926000701d60196cd02000601d6018b1ced230bcf06001a01d601f3010100000e08440e09010303101d11050512000d01d601d128ff09861caec0f2f69b1182a6f893dd0c93f79efbe707de91d9c39305d68cfdb19f02ca85f396b101c683c58db767dda499a92f9390ba871ca589efd109b783a59b08ecc0dfdf07f1bfc6fd02f9c09ff502d0bfecff01e2c093935c000601d601a6afb322a8dfff12adafeb09cecff504f3c4c902cfcffd7dc0f56fefff22fed120b9e514ff9726000701d601979302000601d601951ced230bd106001a01d601ed0101000003141b311a03180b0305020201010e14000a098b010bd5298309861cb8a1a1ffc7118893fae6910c988ea0edc307e0e694f49f05d886d3ccdb02caf7b1d1b501c6c7d0fdd36880f9d48d2fa3abd4e31caee6ffd509baa2aac708efc6959b07f49ad6b102fac2878902d1b3c7bb01e38e849f5d000601c101bdc1bf22b4c6bb12b3d7d709d1f78904f59cad02d0c3b17dec897096bb238ad520b9e51586b326000701c101989f02000601c101a91ced230bd506001a01c101e101000502ff01d102000bdb298909861cc6f1e8cdc91190f7bee1df0c9eb0e3d88d07e4e4edfdf105dafd94f5f502cca1cfa9fb01c7ade2e5fd68b6b9eca32fbbd4bced1cbdb2d7db09bf90f2c908f48ea5b507f8a3adbf02fc84e1e702d2e18f9501e482edf160000501be0143e09cd122c6a09512bd93b909d6f1e704f7e08302d1f0bf7eace770d095239cdb20b9e515919d27000701be0199f102000501be013ac71ced230bdb07001a01be01d001000602fa01e7299509861ce492f5e9cd11a2bec6d8fb0caaf5e9ada107ece2a0919505e0ea97c8a902cef68adb8701c8fa86b6d169a1ba9ccf2feca68d811cdaca87e709c8ee82cd08fd9ec5e90880b4dbdb02ff8a97a302d5bc9ec901e5ecc1955c000601bb01a5d2f522e9d3c912d08afd09e0e7a304fce7af02d4cadb7faea371c3c923c0e720b9e515a6f126000701bc019d9502000601bc01831ced230be706001a01bc01af01010000139102000bf329a109861d81b48385d111b485ced09707f4dfd2a4b905e6d79a9add02d1cac68c9301cac6aa87a56a8cbaccfb309cf7dd951cf7e1b7f309d2cb92d10986aee69d0888c689f703828fccdf02d897adfd01e7d694b960000501b90144eb8999238d86fd12e382c109eadcdf0581eedb02d7a4f70180afdf72b6fd23e4f320b9e515bcc528000701b901a0b902000601b901bf1ced220bf306001901b9011390020005038b010bfb29a909861d94f4e198a911bfdfd3f4ff07fa88c986d105eacac6d1d502d3adc3829b01cbcec1e7dd6ad3e5c2c330bdae92cd1d8b9bd7fb09d9899da9098cb9d195088dfca8df0384939b8702d9fee2f501e8f1f6d157000601d20199adb123a4d3f512efd29909f1ab8705859ea302d98bdf018186877383f523fcfb20b9e515cafd27000701d201a2d102000501d2013be71ced220bfb07001a01d201fb01010000070419150713100405180a09110d0e14000701c10112df02000c8729b509861db295eeb4ad11d1a6dbec9b088285fb99f505f0b7c9a48902d681feb3a701cd9ae5b8b16bbee5f2ef30edffe2e11da8b3888709e2e6adad0995c9f1c908968dd6fb038798d0c302dcd9f2a901eadbc9f50185e0bcb745dee3d523c887a91382c9dd09fba0c3058aa5cf02dbe5fb018287c373f7a924a18720b9e515e0d10cb2eb06bee103a5f501e2c976d73ca320af220c870ae509cf0983038101e701a5694d372321150f0b070503011312de010201ba002d0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1381,2,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 207 0xff902040d0601141605191601014503010e050ff71500053501f10100050601e90100050601e10100050601c90100050601c10100051d01bd021917010f150c18230f0511010c050fbb1200052501bb0100050601ab0100051f01a102121001051019032f1918160101010e050f9f020300000f93020100000f892000050601f90100050601e90100051e01e3020709040201012c03060408040101010110050200000edf1900050601dd020100000ed90205071d110f181701181403010308060403011205021d00450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1381,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block47 (.nil))
      35 218 0x11e10200050601d50100050601d10100050601c90100052101bf021e270d022226180908010201010f0005019d0111bd0200051f01bb0201000011af020b26182e011203040b0c031006010e0511ad02030000119d02150f042d200403181107080c03020e05119b0203000010f93900050601ef0100050601e90100050601e50100050601bf0100050601b90100052001b5020b0b01011818170104142b04010504080701121500052401a701000506019502010000109102090f16480101131a030c0104050101011005020000108302012100430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1381,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block48 (.nil))
      36 233 0x14890201000014830800055b01f7022904020118110601180b0a0101010c0309181801140513f51a00051b01f102130106180c0407280204024002040301100513ef1600051b01e5021e06180c1012020e03060b0e15030217100513e30203000013d51c00050601b30201000013930700050601ff0100051d01e102070607605f085405020e06030c0512df0203000012d31800050601c90100050601bb0100050601a90100051c01a1021104010101183f020202023e0b010e05020000128f0201000012870204022e1b11040102300c070203010e0512850203000011e902013800450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1381,2,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block49 (.nil))
      24 117 0x16ab02111317250e0a040e06180a0c02010e0516a90203000016831b00050601cb0100050601bd0100050601b50100050601053a0115910200050601f50100050601e70100050601e10201000014cd02660b01030201060c120c0b0d18300d0405010101140502000014a7020125002d0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1381,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 207 0xff9022a140e29040318160509010902010e050ff71500053701f10100050601e90100050601e10100050601c90100050601c30100051f01bd02182c01040d030e0f010119210f010e050fbb1400052901bb0100050601ad0100052301a1020f0603032a070b010c15020117011507140112050f9f020300000f93020100000f8b2400050601f90100050601e90100051a01e30208090714202a011510150e020c050200000edf1500050601dd020100000ed9020104072c05182c040b0c0109020c01011005021b00450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1381,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block51 (.nil))
      35 229 0x11e3020a0e110f020a3e180e06010101020e0511e11500052d01d70100050601d30100050601cb0100052101bf02380930070612110601080e1702011405100511bd1600052101bb0201000011af02680e0e081c230c01110718050e010104100511ad02030000119d0208120a53011a100304030204080503011005119b0203000010fb3d00050601ef0100050601e90100050601e50100050601bf0100050601b90100051a01b7022509020d49071b1606050d030e00062001a701000506019502010000109302750338100a092d03050207100c05020000108502011d00430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1381,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block52 (.nil))
      36 268 0x14890201000014830800055701f7020c06141827010107320b050201010102100513f51600051d01f1026d080328082b0401181107020f0103020101120513ef1800051901e702100830290f050a011d010a0601020e0513e30203000013d51a00050601b30201000013950700050601ff0100051e01e302011708019b02042b06090205090c0512df1300051d01d30100051d01cb02120c090f1a1701131d1e12010c0512c90203000012bd1800050601ab0100052201a10237110b0d1818130203180f0801020701020408011405020000128f020100001287021206050a3d1009151e0216010c0512850203000011eb0204181816080b041b170b08070c0511e902034d00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block53 (.nil))
      24 183 0x16ab020803041122781701062c0e090c0516a90203000016831900050601cd0100050601bd0100051d01b702050b0107101f6a20080f30020c0515b50203000015a70201000015930201000014f7020e04080e0a2e150601250b0a08070e0514f53700051901e902011905170129040317010d0b12070e0514e71400051701e3020e0d091607160217011701010c0514e10203000014cf02110502301e11010f08190207040c0e0502000014a9020130002d0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block54 (.cons rankEight1155Head1231component_07Block50 (.cons rankEight1155Head1231component_07Block46 (.nil))))
      22 2003 0x690b03171a18080c01030a0e260802011011000911c60116a70200040006028f011ad388cfe3fd0ffed1fcd5cb0bb5f1b4bd9107a2a5a1b2c505aa9ba9c79903e7a5e6e9db02b68cb5e69702a4b0a48c9d01ba87b9f0c10184f384e2d33c000501d3013e82bdfaeb05001901ce0107a8a3a78105000a01c90102b88be2ab05000501c40101bdd988ef01bba0d4cd019880fd9f0187bfcf1300060af20160dddbab569cece108003901a7012f01001b01a70116a6010402051514070302030117100701080110054ff999efabf70af728a5098661bae1aedf2ca6aca0f11aca9ac6f708ee88ecfd08a886ecd907b4bdacab02e2d7cef302bc94b9b901d4e7e2c560dddbab3f9dd8a5209f9eb9119fafad09849ef304cdcdbf02bbabab75f5f3698eb920eff720b9e513dce108fbcf05e4c302fec50182000501d40136d31ced1c0af707001901d4010b9301040000000b8128af09861aebb9c5bbab108da2c3a3cd0bc0aaf999b707a8f8b5eda305af8bc18bef03eae3d388bd02b8a891f9e102a6bbe5858b01bbb1d7c9870185ecd0eb856293f781d93ebb9d98ad2ccef0a3d71ae2c3af8108f696baab08afd4b2af07bba192ed02e59c90e502beb5dbcf01d6aabda361b69bed3fd7c5c320bcdecf11af92fb098cc0e504d1e8f902bdcbed76e1e569eecf218e8120b9e513eee70983e905e4c30381a301af000601c901851ced270b8106001a01c901fd0100050cc6010b8f28bd09861b8dcaea9c8510a1e08cc4830bcefbbfe7b907b2a085d98d05b5f5aeec8103efd3eacd9302bbb5acc8af02a9b2a6aea501bda08191e96390e28fb72d87cfc1991b84c9a78f0981c38d8508baa7adc107c4e088e302e8e2b9eb02c1cad8a101d8bb898d62b28fe340a8c4ed20e685a111c59eb5099889eb04d7dc9702c0dfe377f8eb6af5a121b88f20b9e5148889098fa705e4c303858d019d000601cd01cb1ced250b8f06001a01cd01c7010005039b01b902000b9328c109861b97ab99a5b110a7cd8f96b70bd392c1d99507b4f4c18a9905b7ef8587bd03f18695f38702bca6eb83b302aa9da6ded101bde48d828563b4b7ca9b2d97eadbf51b8ea6b7930984e292b108bdace2fd07c7bb989702e9e4a0ff02c2beb2dd01d988fa996c000601ce01bfd6f920f1ebdd11cbc6a1099bb0ff04d9b3fb02c1d39778a3ff6b9bdd21c49320b9e5148fa50992cb29000501ce019901000601ce01df1ced250b9306001a01ce01b8010203000804d9019528c309861b9c9bb0ea8710aac3d0bfd10bd59e82d28307b69edee2df05b8ebf0959b03f1dfabc68102bcdfcaa0f502aad2e6f6e701be8692fa9363c6a2a7cd2d9ff8a9a31b9394ff950986b1d58708beefbddb07c8e8dff102eaa594c902c2f89ffb01d9aff2df68000601c701cb9fff20f7defb11ceda97099d84c904da9fed02c28cf178b9c96baefb21ca9520b9e51492f309949d05e4c30386df2f000601c701e91ced250b9506001a01c701b10101000015a302000b9928c709861ba5fbdff3b310b0b0d392850bd9b584c3df07b8f39a93eb05bae5c6b0d703f391d6ebf502bdd188dbf901beca9eeaaf63e9f7e2b12db093c3ff1b9cf28f990989d0dab308c1f4f39707cbc3efa502eba6fbdd02c3ebfab701d9fde3eb6c000501c40140e2b28b2183c5b711d5828309a0abdd04dbf7d102c380a578e4dd6bd5b721d69920b9e5149a8f0997c105e4c30387eb30000501c40137fd1ced240b9907001a01c401a201000604d7019f28cd09861bb4cca6c1b510b994978dd30bdfd7c7aea907bcf1f39dbd05bddc87d9f103f59d97e4e302befba6b4bf01bfb0b0d2d9649fb7fac72dc8bcac891babbde79f098ebfa2b508c6bd83b107cfccc6b302ece9d6bb02c599c29101daf2cdbd62000601c801858d9d21959f9111debde509a5a6bb04debba702c4adb379a5bb67e1ab21e89f20b9e514a4f9099cb705e4c30389bd2f000601c8019b1ced240b9f06001901c801158d02000801c801000ba728d509861bc88d84d48d10c4ee9cb2bb0be885cb91e107c29ae9ffd505c1cfb490e903f881eeb0cb02c0dea3aac701c0b8c8b39164e6e2f08f2de8f2e1c11bbef887a70994fdad8d08ccc7eea907d582e59b02eeeda4e302c780f78901dc8eafd564000601cb01b3b1b521acec8911eb8dbd09abf4e304e1eaef02c6949b79fbe367e1ab2280a720b9e514b3b109a2ff05e4c3038bd52f000601cb01c31ced240ba706001a01cb01f1010100000107008114e502000bab28d909861bd1edb3ddb910cadb9f84ef0bec9ccd83bd07c4efa5b0e105c3c98aaca503f9b499d6bf02c1cfe1e5cb01c0fcd4a3ad658ab8aaf32df98dfc9d1bc8d597ab09989cb2b908cfcda3e507d7ddf4cf02efef8bf702c7f4d1c501dcdca0e170000601c401cac3c121b8d2c511f1b5a909af9bf704e3c2d302c787cf7aa6f767e1ab228cab20b9e514bacd09a6a305e4c3038ce12f000601c401d71ced240bab06001a01c401e401020000000bad28db09861bd6ddcba28f10cdd1e0ae890beea88dfcab07c699c389a705c4c5f5ba8303fa8dafa9b902c288c1838d01c19eda9bbb659ca388a52e819bc9cb1bcdc3dfad0999ebf58f08d18ffec307d98bbca902f0afffc102c8aebee301dd8399a70185e0bcb741d68cc721bec5e311f4c99f09b0efc104e4aec502c7c1a97abcc167e1ab2292ad20b9e514be9b09a7f505e4c3038da701c9fb69e538e11ced240bad0ae509cf0983038101e701a5694d372321150f0b070503011314dd010101c700290101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1373,1,true⟩],1755,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 1961 0xddf2b85098613feb1e0dcdb098af3dac1b506d4e5f5c9c90383d19e95e701e8caabd9f179e9fec1af37b096cca1219cf3fac70b89d1a8ed0ab28eb7893e000601ad01bbafbd8301eec19e9778f5d6bb3fabada52289a8f111a38cad19000d01ae0193b48356e3ed29aadf18e6b90c000701ae01c5bf02000b01ae01df01001a01ae01ef010100000fd902000df12b9709861498c8e9adb50996e6f5dabb06ddc2f8b9e70387ccfcc8e901eafafdf8bf7b89c888a137f8daf88f21c8b6c8890b989298830abfdcd4a746000601a801bff49c8d01f0f9d2b909000501a8013ffea8cb22b5f9bf11b9dcc30c000d01a80194f58d56e3ed29e0f11986f70c000701a801ca9102000901a8011f0df103001a01a801d801000505c601d102000df72b9d0986099ae2d48dbd06e0b7a489f10388f69c84bf01ebe0c482d97bbee0cac73890f1dc8921d6f7b79f0b9cfd92b50ac4a1b3b13a000601a501c1b5e6bb01f1e1e3ef09000601a50199fcad22c4e9d911c1a1f50b000e01a501b5bb56e3ed29f2f71991e10b000701a501cbd702000b01a501f701001a01a501d001000506ec010dfb2ba10986099db59384e906e2afc194cd0389e786aca301eca49db4957be29bcc8b38a180f48521e0cdac830ba099e4810ac7a4c88d37000701cd01b6edaf01f2a79a9308000601cd01acb49922cedf9511c6a5c10b000e01cd01e0af56e3ed29fefb1998fd0b000701cd01ccdb02000b01cd01fb01001a01cd01cb01010000070216121730011812150302010201011000000004021306470a370201060a24000a0f8c010dfd2ba30986099edeb2c0bf06e3abcfd9fb038a9fbbc09501ecc68a8cf37bf3f98ced38a988c08321e5b8a6b50ba1e88ce70ac8e692bb37000601ac01c2f7b0e901f2c9f5a509000601ac01b5d08f22d3d9f311c8e7a70b000d01ac0195f5e956e3ed2a84fd199ccb0c000601ac0103cd9d03000a01ac010dfd02001a01ac01c9010103000608fc010fbb02000e892baf098609a6d5efa6c306e994a6fa8f038cf1fab7c101ee9196a1a77cdeaa91b938d9b687f72282ba84e10babbe81cb0ad1efd0cf3b000601a801c5fac5c501f49a989109000501a80140ecf7d322f1baa711d7f28b0c000d01a80196f6c556e3ed2aa98919b29f0c001401a8018901001a01a801ba01000501a801af02000e932bb9098609ada48cd0f106ee80efd4f5038f8c849afb01efbab5dcfd7db6fdd5a33981dc83ed229ad0e8db0bb3c5cdc90ad9b7c4b507a2ed889903c8bd96e701f5c7dfeb0184fda5df419b83a1238a9ffd11e4bb895a000d01a60197e1e756e3ed2ac79309001701a6019301001a01a601ae010200000fa102000e9f2bc5098606f3e9c6f5890391dec392a701f185c1f1b17ea1aed9ef39b289cbe122b7d2c7870bbd9bc2ad0ae2c182c909d3f88db303cbc0abc3039bfdaf9101c4f780af70ade9f952001901a30198e2c356e3ed2aeb9f09001701a3019f01001a01a301a001000509e6010ea72bcd098606f7da818ac10393c097e1ef01f28cf4d4a97ee8a4dcf739d2a7fbd922cafeb0cf0bc3d4e5c50ae8c7ac8109d9aeac9b03cdc2b9ab039de4e48901c5e5cfb770ecf8b149001901a30199b8ab56e3ed2b83a709001701a301a701001a01a3019701010000000eb72bdd098606ffbaf5b5b1039783c180ff01f49bda9a997ff690e3873a92e4dbc922f1d683df0bd0c7abf50af4d3fef109e49ae9eb03d1c6d4fb03a1b3cdf901c7c2edc771eb95a14f001901a1019ae3fb56e3ed2bb3b709001501a1011e0eb703001901a1010f85010100000ef702000ec52beb0986039a8eb58c9d01f688d387ab0180f29fa8b53acb99efbb2393c2dcbd0bdbebc9bf0aff9f87b309edd9dfe103d58aad9103a4c8cacb01c984b7f572d9cec34e0019019b019bfa9156e3ed2bddc5090015019b011d0ec503001a019b01f601000502ba01f102000ecb2bf1098601f6ee9991c50181a7b7eadb3ae3b0d3b523a283cbd30be0d6c3f10b83e3e6bd09f1e2b6ef03d6cbf7bf03a5f692a501c9d7b39b7388f9ad41001a019f01babf56e3ed2befcb080017019f01cb01001a019f01f001020000010700810eed02000ecf2bf5098601f7b1f2c3810181caf2ec9f3af3bfebb123abd9c0b70be3f395bd0b86e6fb9909f4bdc6a303d7ccfeb303a6e9ece101ca8edadf73a8c0c94b001a019b01e5b356e3ed2bfbcf080017019b01cf01001a019b01ec010005019b01eb02000ed12bf7098601f7d3df9bdf0181dcd0ad813afbc7b7af23b0c4bae90be5c1bea30b88a8c5c709f5eb8dfd03d88dc1ed03a7a3d9ff01caaaaec173b8a4974100190195019cfaed56e3ed2c81d10900150195011c0ed103001a019501ea010005019501e702000ed52bfb09860182808baec53b8bd6cfab23ba9aafcd0be8de8fef0b8babdaa309f8c69db103d98ec8e103a897b4bb01cae1d68573d7ebb33b001a019501a5e156e3ed2c8dd5080017019501d501001a019501e6010200000ee502000ed72bfd0986018291e8efa73b93de9ba923bf85a9ff0beaacb8d50b8ceda4d109f9f3e58b03d9cf8c9b03a8d1a1d901cafda9e773e7cf813e87a2d71c9ac9f910f6acaf08eee0b10483e5ff02b5bd99019dbb9b56e3ed2c93d713adeb0cb2eb06b9f902f7b701e1a175ff35d120971b0ed70add09cf0983038101e701a5694d372321150f0b07050301130ee401020198003b0101000100
      (by decide) ⟨877, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1373,1,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block56 (.nil))
      33 2487 0x50fec010cdb2a8109861ee8808d87a112beb3a1b7c708b3d1bddf890694e6b5e7ed02e6c5e9f58301d790a5f9b570d7e38eeb339ca1b5a51edde0ece30a9fa0a4a109cea68bad08cf879abf039a8cd98f02efd7de9501dcce9ef36fec98a75b000501b80193afef03000901b801e39be903000501b80188ac8f56e3ed269ddb16f89d0c00080fe801f101000601b801c72097210cdb06001a01b801c10101000011af02000ce52a8b09861f809ef8cd9f12ccf8fbc7f908ba9fdb89b70699d2fec2d302e8dff3d8bd01d8b9c5b58b71b0b6d2d533c4c7b19b1ef5f7d0dd0aa7a7f09f09d5edff9308d5eb8181039ccfaab102f1f980ab01ddfbe6cd70c497993e87a2d723af83d16c000901b801e6fcd703000501b8018997b156e3ed26bbe5178aa30c000701b801bfcf02000501b8013ff92097210ce507001a01b801ae01000501b8018b02000cf92a9f09861fb0dccfd99b12ea84afe8dd08c7bc95de9306a3ac8ff89f02ed94879fb101db8c84acb772e1dddaa9349593a9871fa6a598d10ab7b7889b09e4fde6df08e3b2ce8503a1d4ccf502f6bbc4d701e0d6f68171f494fd5e000501b80185b4e503000901b801eebeb303000501b8018aedf556e3ed26f7f917aeaf0c000701b801c58b02000601b801dd2097210cf906001a01b8018a01020000118102000cff2aa509861fbfa2a9e9cd12f2e1b2d8fb08cbb7f4919506a6a0bbc8a902eebda6db8701dbf1cab6d17396f69ccf34adaa8d811fb4e687e70abca282cd09e9c2c5e908e7bba59303a39697a302f7e98cb101e1bf87b772a8fadb64000501b5019598b303001201b501aea356e3ed2789ff17b9990b000701b501c6dd02000501b50140fb2097210cff07001901b501118002000602ed01832aa909861fc8fbbb9f9912f8ca89f98f08ce8ab388c106a898d8d38502efae9182eb01dcb5a3e88d73bab19e9334bdb9a4fd1fbebbfccb0abfbed49909ecc5dac508ea96b4c703a4979e9702f8dce6ed01e284bddb72cc93ef5a000501b8019fdae703001201b801d99756e3ed27968317c0b50b000701b801c7e902000601b8018f2097210d8306001a01b801f901000502e701f702000d852aab09861fcde883f9ff12fbbeb5c99908cfb3d2c49706a994e798b302efe6c696dd01dcd790c0eb73cc8edef534c5c0f0fb1fc3a6f6fd0ac18cfcff09ee87a4f308ebc3fca103a4d7e1d102f996d48b01e2a798ed72dde0b93e87a2d722a4fc8166001101af018beed156e3ed279c8517c4830c000701af01c8af02000501af0141992097210d8507001a01af01f601000602e1019d2ac30986139eb2c18a9108dfa2cc909f06b4e695d8db02f58bc485b501dfeda8e9d375a0f0e88d35a69c80e31ffdaab3d50ad4b8e6c70a809aa19b08fbe6d8d903aade8b8902feccf2f301e5c7dec574b0f7b154000501b201e5d6d303001101b2018df08956e3ed27e49d17efab0c000701b201b4bd02000b01b2019d01001a01b201cf01000502e101c902000da12ac7098613a49b98aaa508e1f58b87cb06b6deb2e3b702f5fcaead9901e0b1829b8f75c4abe9d135b6ab98df208780a8b90ad7d5b8930a839db5f708fec1e88d03abdf91fd02ffc0cdaf01e68d94e974d490c558000501af01efcc8f03001201af019afd56e3ed27f0a117f6c70b000701af01b5c102000b01af01a101001a01af01c801000608d301a32ac9098613a78fc3faaf08e39eaac3a106b7dac1a8e502f6b4e3c18b01e0d2eef3ed75d689aab335beb2e4dd208beba2eb0ad9a3e0f90a84df80a508ffefafe703ac9fd5b702fffabacd01e6afeffb74e5dd8f3e87a2d720f4c6ed5c001101b2018eb0b756e3ed27f6a317fa950c000701b201b68302000b01b201a301001a01b201c501000505f201b702000dad2ad3098613b5d59e8ae108e9ecc7edcf06bcc78a83cb02f8ceeda4c501e1fc8eafc376aedcee9d35e6d8e0d320a48286e50ae1abacf70a8ca6f48b0986d396a903aee2a6d903829bdce301e7ddb7d575bddc8158000501b2018dacc303001101b2018f9bd956e3ed2894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201b60102000010a502000db92adf098613c78fa3eb9d08f1e484d3d306c2afe1a3df02fba1ac9bf101e3c79ac3f777998df2e9369786a8c720c183e5910aeb81a1db0a95b0b29f098ee4c4c503b1e5bbb50384f6ec9701e9addac176a7a7bd5e000501df01ab8cf703001201df019cb556e3ed28b8b918a1ef0b000701df01bbd902000b01df01b901001a01df01a40102000032061b2c030130040903040203010e0000003a08011d0b010c2e021810120c0101011028000705f301010700810000000dbb2ae1098613ca83cfbba708f38da48fa906c3abefe98d02fbd9e1afe301e3e9879cd577aaebb3cb369f8df4c520c5eedfc30aeccfcac10a96f1fccd0990928c9f03b2a5feef0385b0d9b501e9d0b5d376b8f4873e87a2d721b087d510f6acaf68000d01af0190b1ef56e3ed28bebb18a5bd0c000701af01bc9b02000b01af01bb01001a01af01a101000505ea010dc52aeb098613d8c9a9cbd908f9dbc1b9d706c898b8c3f302fdf3eb939d01e592a6d8ab7883bef7b536c7b3f0bb20de85c3bd0af4d796bf0a9eb9f0b30996f5f2e103b4e8d0910387d1fbcb01eafdfdad7790f2f93eb3c2a721c8edab1182b4ff61000e01b2019d9156e3ed28dcc518b7c30b000701b201bee502000b01b201c501001a01b2019301010000108902000dcd2af3098613e49ad88c8108ff80bfa8af06cc88f2d9ab02ffd5bfe2e501e699d9bba378cab4fabd36e7d2a0b320f1b1ad850afb90b9d70aa4c099eb099cac91c903b6eaddf90389b9b0c301ec88e9f577d7a5a13ed8b1ff21dcd8a3118cbc976a000d01af0191f2f956e3ed28f4cd18c5fb0c000701af01c0ed02000b01af01cd01001901af01108801020000000dd32af9098613ecf7dafc9f0982fc9ddbb106cefd9ea9b50380fedf9ebb01e6ff9fc5bd78ffcdbce336ffe984ad20fff29c9b0afffbb4890aa984f8f509a0b4e8d703b8aca8a7038ae6f89d01ecf0fbab788c8aff3ef485e121ebc8bd119481c968000e01da01b3a756e3ed2986d318d0e50b000701da01c2b302000901da01200dd303001a01da01ff01010000070f02190b070604131404331003030110000000050e053018090f0b0d100205010c04030402122c000a01b1010dd92aff098613f5d4ddecbd0986f7fc8eb306d1f1c9f9bf0382a7feda9101e7e4e5cfd779b4e5ff893797ffe8a7218eb38bb10b84e6aebb0aadc9d7ff07a2ed889903b9edf2d501edd98ce178c0f0dd3f8fd9c321fab8d7119bc6fb08eee0b10483e5ff02b5bd990192f3d556e3ed2998d918dbcf0cb2eb06b9f903c3f901e1a175ff35d120971f0dd90add09cf0983038101e701a5694d372321150f0b07050301130ff7010101a700390101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1373,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block57 (.nil))
      24 2145 0x12d102000c9729bd09861dc394e4f89511dbbfd694f30886d78ff29d05f3eac7b1d102d7c7dad0df01ce91b6b0b96bfcf7f4e7318a9f9de91db9acabbf09e8b9b995099af0ab9108a0fa94cb0388fae3db02e0a8dc9901ebe3a29d5b000601bc01bbac8523dccef1139be98d0a88bd93058d9dc702dfb3cb0182d2db6df3c524d19720a1dd15fdc127000701bc01aaa502000501bc013cf32097220c9707001a01bc01050fce0112bf02000c9f29c509861dd6c787e3ad11e79184d59b088bfc8de0f505f7db81c78902d9a9afa0a701cf98e993b16cc3edf7ef31aabdcde11dccd8958709eef2dcad09a0f6d4c908a6b0b3b3038afcf1c302e290919101ecfe90f55b000501d50146e9d09d23f48aa913a8b8e50a8f8bbb0590cacf02e19ab30183a8c36ebbdd24e99f20a1dd168bf928000701d501acbd02000601d5019b2097220c9f06001a01d501be0102000002020304010131019016020a0907140215000901e80112b502000ca329c909861de0a09998f911ecf9dbf5af088ececcd8a105f9d39ed1e502da9a99c88b01cfdcc2c4ed6ce7a8f9b331bacce5dd1dd6ae89eb09f28fadf909a3f9e9a508a98bc2e7038bfdf8b702e383ebcd01edcbc8a15b000601eb0180e2a923ffe88513aee0d10a92b2cf0592a19302e28de70183d3b76edfe924f5a320a1dd16939527000701eb01adc902000601eb01af2097220ca306001a01eb01b40102000005130e222208062a0602060902020314000514010f080c141c01181205170218120501011011000704cd01010700810000000cab29d109861df3d2bc849111f8cb8ab5d70893f3cac6f905fdc3d8e79d02dbfbee97d301d0e3f5a7e56dae9efcbb31daeb95d51de9d9f3b309f8c8d19109aa8092dd08aec1e1cf038e80869f02e4eba0c501eee6b6f95e000601bc01af86c12497a3bd13bbb0a90a9980f70595ce9b02e3f4cf0184a99f6fa881258dab20a1dd16a1cd27000701bc01afe102000601bc01d72097220cab06001a01bc01a301010000129b02000caf29d509861dfdabcdb9dd11feb3e1d5eb0896c689bea505ffbbf5f1f902dcecd8bfb701d1a7ced9a16dd1d9fdff31eafaadd11df3afe89709fbe5a2dd09ad83a7b908b19cf183038f818d9302e5defb8101efb3eea560000501bc0147c698cd24a3819913c1d8950a9ca88b0597a4df02e4e8830184d4936fcc8d2599af20a1dd16a8e928000701bc01b0ed02000501bc013deb2097220caf07001901bc01129a02000504db01fd02000cbd29e309861e9fa3cab5a71292e29386b1089fe6e5dfff0686a0dbd7bb02dff7cccad501d394c7c6b36ecde8c3ad32a3afc1c31e959cc0f50a8789c0a709b7ceaffb08badbe6f90392c4e5a902e8f3f7d301f1c2efff5a000601d2019797f724cc899b13d7e3cf0aa7f1910f000501d201e7fbf90185eaa970cab725c3bd20a1dd16c28b13000701d201b4d702000601d201b12097220cbd06001a01d201fc01000501d20101020f0c0612186e0a04142f020d000901d201f502000cc129e709861ea8fcdbeaf31298caeaa6c508a2b9a4d7ab068898f8e29702e0e8b6f2b901d3d8a0f7ef6ef1a3c4f132b3bed9bf1e9ef2b5d90a8aa691f309bad1c4d708bdb6f6ad0393c5ec9d02e9e7d28f01f290a7ab5a000601cd01aeaa8324d7e6f713de8bbb0aab98a50f000501cd01e8efad0186959d70eec325cfc120a1dd16c9a713000701cd01b5e302000601cd01c52097220cc106001a01cd01f401020000030902010c102c30181102020312000a038401e902000cc729ed09861eb7c2b5fba512a1a7ed96e308a6b5838aad068b8da4b2a102e291d6ae8f01d4bde782896fa6bc879732cbd5bdb91eadb3a4ef0a8f918ca509bf96a3e146000701b70187b6cb01f384baad08000601b701d1859524e9b3c113e7c79d0ab093830f000601b7019cbb0186d5cb71a4d525e1c720a1dd16d49112000801b701b501000601b701e32097210cc706001a01b701e8010005038401e502000cc929ef09861ebcaefed68b12a49c98e6ed08a7dea2c683068c89b2f7cf02e2ca8bc28101d4dfd3dae76fb899c7f932d3dd89b71eb29e9fa10a90dfb58b09c0d7ee8f46000601cd0195c7fa8501f3ab968309000601cd01dcce9b24efa2af13eadb930ab1e6cd0f000501cd01ead6950186eb8571b6db25e7c920a1dd16d7df13000701cd01b7fb02000501cd013eed2097210cc907001a01cd01e401020000090e011808090c0c0712062a1e010e14000704ab0111dd02000ccd29f309861ec688908bd712aa84f0878108aab0e1bdaf068e81d082ab02e3baf5e9e501d5a3ad8ca36fdbd4c9bd32e3eca1b31ebbf494850a93fc86d709c3db82eb47000601b70196c980f901f3f8cdaf0184fda5df48f3e0a724fb808b13f182ff0ab58de105d28ee502ebc9c9018795f971dae725f3cd20a1dd16defb36000701b701b98702000601b701812097210ccd06001a01b701dc01000501b701d102000cd329f909861ed4cdea9c8912b2e1f2f79f08aeacbff0b10690f5fbd2b502e4e495a5bb01d688f396bd7090ed8be332fc8385ad1ecab5839b0a98e7818909c89fe1f507a2ed889903988acba702b6a4adb301aef2a0a354cfddeb2ca9e1f516a194b30c8bb1fd05d28ee5039782f50187d6a779d29d56e3ed2685d316e9e50182000701b801bad902000601b8019f2097210cd306001a01b801d00102000011cd02000cd529fb09861ed9bab2f6ef12b5d69ec7a908afd5dfac870691f28a97e302e59ccab9ad01d6aadfef9b70a2caccc533848ad1ab1ecf9ffdcd0a9ab5a9ef09c9e1aca308cafec3b10398cb8ee102eeaa96bb01dbe68dbd6fb7b2c93e87a2d72382e48110f6acaf08eee0b104e0fba702b5bd990187ebe156e3ed268bd516edb30cb2eb06b9f903bb9f01e1a175ff3fa92097210cd50add09cf0983038101e701a5694d372321150f0b070503011311cc010201bb002f0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1373,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block58 (.nil))
      24 2047 0xbcb28f109861c8af799fdf110ecfadcb1f70c84d7d4a3d507d4b7e496d905cefe9ee5fd02c6e7f6dcf301c48b9484c566db96d7db2ed7fed6b51c81cc80d309ab99aaf108e1b4a1bd07edb6efef02f5e6e0bf02cf92a5a501e0a486d95e000601c10183d4a121fdda9d12a3f48909c9d59704edb1bb02cea2ef7ca3bf6fb6a522eccb20a1dd14f4ad26000701c10195c102000501c10139f71ced230bcb07001a01c1019b01010000148f02000bcf28f509861c94d0abb3bd10f2e3b3d28b0c88ebc9bad107d78aa38e8505d0f6bbf0d902c7d8e184d701c4ceedb68166fed1d99f2ee88deeb11c8ba1f5b709aeb5fcbd08e4b7b69907f091ffa302f6e7e7b302d085ffe101e0f1be8566000601be019ae6ad2289b7f912aa9bf509ccfcab04ef87ff02cf96a37cceb36fdce122f8cf20a1dd14fbc926000701be0196cd02000601be018b1ced230bcf06001a01be018e0100050ed4010bd128f709861c99bcf48ea310f5d7dfa2950c8af5c4868f07d8b3c2c9db05d1f2cab68702c8919698c901c4f0da8edf6790af9a812ef095baaf1c908cefe909b084a5a308e5f980c707f1bfc6fd02f7a8aaed02d0bfecff01e19899db5d000601e601a6afb3228fa6e712adafeb09cecff504eff3a102cfcffd7ce3ed6fefff22fed120a1dd14ff9726000701e601979302000601e601951ced230bd106001901e6011489010100001602180512050e3501150a0d01040e000000060b1903181b1503150b1c0a0c25000b01ea01d528fb09861ca39685c3ef10fbc0b6c2a90c8f89b99d8b07db8681c18705d3eae7c0e302c98280c0ad01c5b4b3c09b67b3ea9bc52f80a4d2ab1c99e2e4cd09b3a0f6ef08e8fc95a307f49ad6b102f8a9b1e102d1b3c7bb01e1e5d1875c000601ea01bdc1bf229b84c312b3d7d709d1f78904f1c9e502d0c3b17d8ee17096bb238ad520a1dd1586b326000701ea01989f02000601ea01a91ced230bd506001a01ea01fd010100003a0e120d01022409030c0110000503ab01030c040101031811060b3b0317010f0603011213000b03a901db298109861cb1dbdfd4a111849db9b2c70c95a7a8ffc507df81dff48905d6df9390ed02caab9ffc8301c699f9cab567e982ddeb2f98bbb6a51ca8a3d3e309b88bf1a108edc0f4ad07f8a3adbf02f9eafc8f02d2e18f9501e2d9e4895c000501c10143e09cd122acd18d12bd93b909d6f1e704f48bcb02d1f0bf7dcf8f70d095239cdb20a1dd15919d27000701c10199f102000501c1013ac71ced230bdb07001a01c101eb0101000013cb02000be7298d09861ccee793f5851195d7bf93830ca1e388c4b907e6f99cda8d05dcc7eab18102ccfddef3af01c7e585dee968d3b3e2b72fc8e8fe991cc5a5b28f09c1e1e68508f6cab2c10880b4dbdb02fcee90eb02d5bc9ec901e4c28a8d66000601e801a5d2f522cfeaa112d08afd09e0e7a304f98f9702d4cadb7ecfeb71c3c923c0e720a1dd15a6f126000701e8019d9502000601e801831ced230be706001a01e801ca010200000a0c1c1717022c0306130d0c0c000000100101120405160101050d1e181814051026000a07e2010bf3299909861cebf2c895e911a791c4f3bf0cae9ee889ad07eef0d9c09105e2b0c1d19502cfd09deadb01c9b091f39d69bde4e7832ff996c68d1ce2a790bb09cbb7dae908ffd3f0d50888c689f702fff1a5c702d897adfd01e6aab0915d000501b80144eb899922f383b512e382c109eadcdf04fe92e302d7a4f77fd0c772b6fd23e4f320a1dd15bcc527000701b901a0b902000601b901bf1ced230bf306001a01b901a901010000000bfb29a109861cffa4eb818111b2e2f3b3e707f495d7aee905e6a0fbe6cd02d1b1f2baa301cab7c4d6956a84daea8b3099b4f6851cf5d2fa8309d1f0fe810985da9a8d088dfca8df0381f3b3af02d9fee2f501e7c59ee95d000601d40199adb1238abeed12efd29909f1ab870581bfeb02d98bdf0180a6af7383f523fcfb20a1dd15cafd27000701d401a2d102000501d4013be72097220bfb07001901d4011395010100001013010414182d0101250c0211020315000a039001f702000c8729ad09861d9cb09fa1e511c49cf994a307fc8d9494ed05ec89d386e102d484b1b1cf01cc82d0eac96aef8beed730c9e2bdf91d92d4d8af09dbc6f2e5098ee3d8a108968dd6fb0384f6c88b02dcd9f2a901e9adc4ed5a000501bc0145dee3d523add8811382c9dd09fba0c30586c3b702dbe5fb0181a78b73f7a924a18720a1dd15e0d128000701bc01a5f502000601bc01a32097220c8706001a01bc01f60102000012e902000c8d29b309861daaf5f9b29711ccf9fc84c1088088f2c7ef05eefdfed6eb02d5add0eda501cce896f4e36ba4a4b0fd30e1f9a1f31da195c7c509e0b1ed970993a8b7ab089a96ae890386b892b902de87ba8301eaa1d7ef60000601d40181bee723bfa4cb138c85bf0a809ba10589859d02dd93890181e7b96d99a724b38d20a1dd15ebbb27000701d401a7c702000601d401c12097220c8d06001a01d401e801020000150a01011b1037011d120d05050101011016000701c10112df02000c9129b709861db4cf8ae7e311d2e2d3a4d50882dbb1bf9b05f0f69be1c702d69ebb958901cdabf0a69f6bc7dfb2c130f288b9ef1daaebbca909e3cebee30996abcc87089cf1bdbd0387b999ad02defb94bf01eaef8f9b0184fda5df4698d0f323cb82a71392adab0a83c2b5058adbe102de86bd018292ad6dbdb324bf9120a1dd15f2d70cb2eb06b9f903a8d301e1a175ff3cd52097220c910add09cf0983038101e701a5694d372321150f0b070503011312de010201ba00290101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1373,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block59 (.nil))
      29 2746 0x1000601de011abfa7ac98b50ff2e4b48ed30badb5b7c1a9079cf3baccbd05a6a1bc84f103e4bcbd95e302b4a6be99bf02a2d7bea6d530000601ae01018490bf9d9b06000501a8013dd4bfd1f305001901a3010502fb014c019e01280af703001a03c901c9010ba7024fbdf684c99f0af7289d098601b8fdbef5d960f2bfb7c72c85bfdf891ab6bfec9f08e7bff9b508a1f1eeb107b4bdacab02e0d0cfbb02bc94b9b901d3c9fcbd6095feb33f9dd8a52087aa91119fafad09849ef304ca98a702bbabab759ebb698eb920eff720a1dd13dce108fbcf05e4c302fec578000502ab0136d31ced1d0af707001a03cf01a401030300070f9c010602bd011ad7c697deb31081aa8e9f850bb7e79cbadf07a3c1d7f6eb05ab8e84dfd703e7f7dee8f502b6c0c7fcf902a4e1b8f29301baa6deb1af018589b190fd61cb92fbb13e8cf4e5e546001901f70107a2ed889905000a01f20102b6a4adb305000501ed0101bf86d0c901ba95e88501989ac4f10188bbcbeb14000503ab0160edfda556ebdee754cfddeb4783ecf93fd7c5c33e87a2d732de96fb2dbec3f92ca9e1f520a4d4b71eb8c0fd1cf99fcd1c9ac9f91ba5c2af1acca1933c003101a4013a01001b01a401169f01101709370905010a060e1c141c030102010112055086d2c79b990b8128a709862cade5daff1aced6d09908efc7c5b308a9b9e29707bba192ed02e393a0dd02beb5dbcf01d58bc6eb60edfda53fd7c5c320a4d4b711af92fb098cc0e504ceb0d102bdcbed7689dd69eecf218e8120a1dd13eee70983e905e4c30381a37f000601d301851ced1b0b8106001901d3010b8f0103000015e902000b8f28b509861af9be94d9fd1095d8bfcfcb0bc6acf6cb9107ace2b498c505b1f2eac59903ece4a7c3db02b9cbbc889702a7d5e4c29d01bc93d79ec10186b2d0ccd362c7a1c0df2ce69aeef11af0c3a8f708faebe2fd08b484ead907c4e088e302e6d6f8f302c1cad8a101d79ac8c579000601e001a8c4ed20cddcb911c59eb5099889eb04d49fbf02c0dfe3779ff36af5a121b88f20a1dd148889098fa705e4c303858d2f000601e001cb1ced260b8f06001a01e001e80102000004070d018e02161a08050c0a11000709e70115d902000b9328b909861b8397a68fc9109bc196efdf0bcac0ebe28d07afb4f38ff105b3eb87cff503ee95cecbaf02babca6affb02a8c095c6e901bcd7b0cffd62eadcc2a32cf6aa86ed1afa999ddb08fe88b4c908b787ffb507c7bb989702e7d7ffe702c2beb2dd01d7e7fff16d000601ca01bfd6f920d9ba9511cbc6a1099bb0ff04d5f68302c1d39777cae76794b321c49320a1dd148fa50992cb29000501ca019901000601ca01df1ced250b9306001a01ca01d801020000000b9528bb09861b8883eeeaaf109eb5c2bfe90bcccae6adcb07b0de92cbc705b4e79695a303eeeea28f9902baf4dbc3ed02a8f5ae898f01bcf99da8db62fcba83852cfeb1d2eb1aff84988d08ffd6ddaf08b8c9c9e307c8e8dff102e898c3a102c2f89ffb01d88edbc76f000601cd01cb9fff20dfa98311ceda97099d84c904d6e1a502c28cf177e0a16794b321ca9520a1dd1492f309949d05e4c30386df2f000601cd01e91ced250b9506001a01cd01d10101000015c302000b9928bf09861b91dd809ffb10a49e99dffd0bd0dedbc4c707b3b0d1c2f305b6dfb39fff03f09fc996ed02bbe5c5ebd102a9dfdf8ddb01bdbcf6da97639ff584c92d8ec0eae71b88da8cf10982f3aefb08bbccdebf07cbc3efa502e999ca9502c3ebfab701d8dc92f372000501c70140e2b28b20eb86df11d5828309a0abdd04d8b7e902c380a5788b956794b321d69920a1dd149a8f0997c105e4c30387eb30000501c70137fd1ced250b9907001a01c701c20102000015ad02000b9f28c509861ba0a2dab0ad10acfb9cd09b0bd6fccba78107b7acaff5f505b9d3def08903f2a9c3e2ab02bd8ee5a7a701bea2bce4b163d58dc6ef2da6d7cee11b979afc870987dea9ad08c091bdc907cfccc6b302eadb94c302c599c29101d9d0a5f56c000601cb01858d9d20fcd3a911debde509a5a6bb04daf9cf02c4adb378cbc36794b321e89f20a1dd14a4f9099cb705e4c30389bd2f000601cb019b1ced240b9f06001a01cb01ac01000901cb019102000ba728cd09861bb3d4fd9bc510b8cccb90c30bdfa4b5d4f907bcd1ade4cd05bdc49985c103f58c91f1d302bef0b9f6ef01bfa9efc7a9649c83c9f72dc6f5fed91baac6e5cf098e97ccc508c697e78107d582e59b02ecdda2ab02c780f78901daeb94cd66000601cb01b3b1b521948ee111eb8dbd09abf4e304dea6d702c6949b79a1ab6794b32280a720a1dd14b3b109a2ff05e4c3038bd52f000601cb01c31ced240ba706001a01cb0190010203000601f101158302000bab28d109861bbdae8ed19110beb5a2b0d70be3b8aaebf507bfa3ecdbf905bfbcb6909d03f6bdb8f9a702bfe1a49ed301bfedc8f8e564bfbecbbb2dd78596d51bb49cdab30991b49e9108c99afbdd07d7ddf4cf02eddea99f02c7f4d1c501dbb8cbf967000601f001cac3c1219fecbd11f1b5a909af9bf704dffd9b02c787cf79cc9f6794b3228cab20a1dd14bacd09a6a305e4c3038ce12f000601f001d71ced240bab06001901f0011582010200000e081a112411010108260e010b130005059b010c1a0c0804121e0b101518010c000801ee01010700810000000bad28d309861bc29ad7abf710c1a9ce80e10be5c2a5b7b307c0cd8c97cf05c0b8c4d5cb03f7968cbd9102c099d9b2c501c08fb5d1c364d19c8c9d2ddf8ce2d31bb987d4e5099382c6f708cadcc68b07d98bbca902ee9eecd902c8aebee301dbdfa7cf6a000601ea01d68cc721a5dbab11f4c99f09b0efc104e0e8bd02c7c1a979e1d96794b32292ad20a1dd14be9b09a7f505e4c3038da72f000601ea01e11ced240bad06001a01ea01fb01010000170d2707160413050c310b010c0000001f1a010606020d080d1818190c22000b03b101b328d909861bd0e0b1bca910ca86d0f0ff0bebe09599ed07c4c8eacad105c3acf0a5d503f9a08788cf02c1c2f8ee9b01c0f4fbdbdd6586b4cec32df7a3c6cd1bc7c8c3fb0997edc1a908cfa1a59507dd9493b702efe0b78702c9dc86bd01dcd3bad162000501c10141f8e7d921b7a7f511fe858109b5ea9f04e3aaa302c8eeb77aa2876794b322a4b320a1dd14c98509aceb05e4c3038ef901c9fb69e538ff1ced240bb33c001a01c101e70101000014c102000bbf28e509861bedebe5dd8d10dbc0d6d1bb0bf89bf4dee107ccc0a7b0d505c995c7c5e902c495b7e5c701c2c087f09165f0e5d38f2ea7d18ec11be4caa2a709a1c3b68d08d8aae3a907e5a5c1d302f2e3cbe302ccb795f101debbe0d566000601ea01be9dfd21dac1891290fcc509bfdfdb04e8adef02cbc8d37ba2e36ec2f122c8bf20a1dd14ded926000701ea01929d02000601ea01bb1ced230bbf06001a01ea01c0010200000106121304192a061708010b05010e000000152c251304011701060d0512010401011028000a01c5010bc928ef09861c868ad1a38b10ea86b0e1ed0c82cdd9d89707d38ec4db8305ce8290a0cf02c6afc1c98101c3e9a7abe766c9b996f92ecff78ab71bfce186a109a9cb828b08dff2d78f07ec89a89502f5a69d8502ced8b88701dffdab830184fda5df42f88b9b21f7ebaf12a0e09309c881cd04ecc69902cde9957c8e856fa38722e6c920a1dd14f0df0cb2eb06b9f90394fb01e1a175ff39ed1ced230bc90add09cf0983038101e701a5694d372321150f0b070503011314a1010101bb00310101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1373,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0x10830200051a01f9021b0522111107192d100108030c0f00053001f10100050601db0100050601d30100050601cd0100053701cb020f0318160204124a220d01181803070f10050200000fbd0205081230181813011003060201010e050fbb020300000fb13200050601a3010005060199020100000f870700050601f90100050601f30100051d01ef020712161a06121701081030010c050eed020300000eed1800050601e9020100000ee702010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1373,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block61 (.nil))
      35 212 0x11eb0202301609050507042903021303010e0511e91500052101e70100052101df0218021206220e0908030b110c0c020413100511dd1600052301d30100050601cf0100051d01c5020610201f0a021924070203010c0511c30203000011b118000506018d0201000011830700050601fd0100050601f90100050601d10100050601cb0100050601c90100050601b90100050601a70100052f01a502053018040f052c15010302020c0510a302061918060e04110201010221100d07051005040000109502010000108b02013200430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1373,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block62 (.nil))
      36 283 0x149f02000506019301000506018d0201000014810226081a150314041601010611011114080301121b00051c01ef020605060502124d0108100710010d010602010101141700051e01cd0201000013ad02010216211848230c010c06061f060309100502000013991f00051b01f9021701100c202107290c140a0512f71000051f01eb0100051f01e1021404021817200b05191b0b0702020e0512df1400052301d30100050601c10201000012b702210c052905152201060b01010c0512b50203000012a7021a1a1602180a07040201111f070507020202120512a5020201182b0c0a052f030c010c0c05040000129d4900050601ff0201000011f7021a0a0821061702150304141703130301100511f502031e00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1373,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 197 0x10830200051c01fb02151d2c1705180d080507070503010e1100053f01f30100050601db0100050601d30100054c01cf0213030d250e0615041b310a050fcd1000053101cb02040d02190a0a042f1913010d0a01010410050200000fbd021f050d0a010628012d06130201010e050fbb020300000fb13200050601a3010005060199020100000f890700050601f90100050601f30100051b01ef020f061b0f1a1922240c010a050eed020300000eed1600050601e9020100000ee702010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1373,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block64 (.nil))
      35 252 0x11eb02090c3418300d14020505010101010e0511e91500051d01e70100051d01df021609112701143b01070208080c0511dd1200052301d50100050601d10100051d01c5020419022010111807181403020c0511c30203000011b118000506018f0201000011830700050601fd0100050601f90100052101d302641102190e0604181503290304160201100510d11600055e01cb0100050601c90100050601b90100050601a70201000010a50271170804140810110501012d03110503100510a302041818180b0604032308030101020205080202041405040000109702381112010c1101350f0b0a05109502030000108b02014f00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1373,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block65 (.nil))
      36 342 0x149f02000506019301000506018d020100001481020318080f190710290802070801030301101900054701f1025405071008062a18181701010c0513ef02180b15032f1619020207010905010e0504000013cf0201000013ad020d0108020a1e0807070a1701181802070d03120502000013994800055301fb0211070a0e1701270105020d08041809010708120512f71800051701ed02540c0a06031d180b050107010c0512eb1200051901e302120805150411021d3e0a090b03020e0512df1400052501d50100050601c10201000012b90219011c0d0805300e0604061b07090e0512b51a00054801a70271040330140f03020104030d0b180e0b100512a502080b0728330401180b110503040701011005040000129f02081008180a0e67070a1818040c0305011005129d0203000012810201000011f902161a0512070b06071821030a02010e0511f502036400450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block60 (.cons rankEight1155Head1231component_07Block63 (.nil)))
      29 576 0x179d0201041703180e78060202120402180207030901031405179b020b3c032e01130606100d020901020e0504000016cd0201000016a33700050601ed0100051f01dd0234080a2f03300e0a0c060c070b010e0515d91400052901d50100050601c70100050601b10201000015950201062a290105141b0b0d02010c051593020300001587021e1a1c0b0d0f020103030711180a0e01100515850203000014ff0204011022181104020729010d080201014a00061801eb0203020101020c1312782e02180d050502100502000014c50201000014a5020601263a2719040106010a05022d002c01010a4501180206021a180810090a05151b0c01070401120000001e0e010827011c1d260109010c23000718011a0602160413040118301307110203011000001300080382010601de011a93d69de79f0fd8cdabbdf90b9adbe899fb0791809fb3b7059dc4b994d303de9ecdb3a924000601ba01029ef8e1d1ff06000601b4010182b6f299d106000501ae013ceef9c7d905001901a90107a2ed889905004c01a4012801001b01a4011799010bcf024ebb82d9b5dd0ae5288b098602b0aadfe6bd01b6ccecd78b5fd2f5f0d52bbcfbb39b1a8afd9edd08d8ff8a9f0894a3d19307a8a3a78102dc8bf0b102b88be2ab01d0edc3b75ef7cd993eb5c6ef1fd2c4b31182fc8708f5aed904c2d2f502b7a48173ddb167e1ab20b9e520a1dd13bca308eced05e4c302f9cf01c9fb69e535f91ced1e0ae50add09cf0983038101e701a5694d372321150f0b07050301130bcc010301a800070101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block67 (.cons rankEight1155Head1231component_07Block66 (.nil)))
      29 280 0x179f020803010145720405180717140c05179b020a0d010a232c040b1a0d03070f010e0504000016cf0201000016a502010517141f220c19010a0b0102010e0516a34200052101ed0100052101df022f1911070a0b0317012e020207010e01100515d91600052b01d70100050601c70100050601b102010000159502060d0718080f2e072b01120501010e0515931a00051b0187020201010101183d0a614610090102160110051585020300001581020f02010a4c0703120629030201020e0514ff02370b050107070a180612160217011802070702050101160504000014ed020a1a420f1b1701020701070203030e0502000014c50201000014a50217012532060101050c03041902070f011005027d00370101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1367,1,true⟩],1755,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 1951 0xffd02000ddf2aff098613f39ad9a7d10985e99cfadf06d188f38d9b0381f8b4a8f501e7c89fb29379a5ebefcd379199e1a3218aa987950b83b8ad870aaca6b5db41000601aa01b9b7bcc901eec19e9778b284f13f87f6af2289a8f11199b7c719000d01ab0192e1c956e3ed29aadf18e6b90c000701ab01c5bf02000b01ab01df01001a01ab01fc01000603fe01f12b910986148da38fbedf0991d5e490f106d9e18594f50385f1f6dafb01e9f7c79cfd7ac4dc95a337d9b5c3ed21b5d3a8db0b91f18dc90ab9ed84b53c000601ab01bdf9d6e701f0f9d2b909000601ab01dac3a122b5f9bf11affb890b000e01ab01a1e756e3ed29e0f11986f70b000701ab01ca9102000b01ab01f101001a01ab01e501000509ab010df72b9709861495fba1c6b90995cfa6c2f706dcd3e0c29303879ab7c0fd01eadcd4c0cb7af9d6f79537f1bee4db21c48c899d0b96d9addf0abeaf9ed33d000601a801bfbab4f101f1e1e3ef09000501a8013ff687c722c4e9d911b7bc9f0c000d01a80194e1f156e3ed29f2f71991e10c000701a801cbd702000a06dd010df702001a01a801dd01000502cd01d902000dfb2b9b09860998a0a88efb06decaf2e0a703888ae2daa901eba08882ff7b9cfe8de13881c4facf21cddcc9c90b99f498c30ac1b0dae73a000701a501baf3cd01f2a79a9308000601a50188b58b22cedf9511bcbd830b000e01a5018ccd56e3ed29fefb1998fd0b000701a501ccdb02000b01a501fb01001a01a501d801000505b5010dfd2b9d09860999c8e8f4fd06dfc6bbefb10388c2f8a6ff01ebc1e1e4997baed1d9873889c885c921d2c4e9df0b9bc1cdf50ac2f1b8f137000601a801c0fb92fb01f2c9f5a509000601a80191cbed22d3d9f311befdb50b000d01a80195a1fb56e3ed2a84fd199ccb0c000601a80103cd9d03000a01a8010dfd02001a01a801d501000506d601c702000e892ba9098609a1bbedd98906e5abf2c9ed038b93f9f38301ed8bfcabb57c98c79ceb38b9dac7a521efb6aae30ba5928ea10acbf5edad3a000601bc01c3fccf8f01f49a989109000601bc01c8d4b922f1baa711cdffe10b000d01bc0196a28f56e3ed2aa98909001701bc018901001a01bc01c601020000010518181403010a201509010c1200070cc7010fbb02000e932bb3098609a886b1d79306ea95e0959f038dace5f2b101eeb4bd91b77cf0e995a938e1e9fe872287bfcbd10bad95999b0ad3b9c3df079ee4b18b03c6bdebf501f5c7dfeb0184b2f4dd40f6c6a3238a9ffd11dac1db5b000d01ac01978cf556e3ed2ac79309001702cf019301001a01ac01ba010200000fad02000e9f2bbf098609aff9b6bb9f06effb96efdb038ffde7beb501effed7d8d37ddaded98d3991fcbfe322a4b18cd50bb6e5d9c70adcbdf89b09d3f88db303c9bfa889039bfdaf9101c488eccd70ade9f958001a01a3018d8956e3ed2aeb9f08001501a3011f0e9f03001a01a301ac010006058801a72bc7098606f3e9bbac830391debdf18d01f185beddbb7ea1ad86a539b288ebcb22b7d28dad0bbd9baf8f0ae2c0f0c309d9aeac9b03cbc0a5c1039de4e48901c4f6fde570ecf8b148001901a30198e2c156e3ed2b83a709001701a301a701001a01a301a3010006058301b72bd7098606fbc684a4d303959fead6bd01f3938ce78b7faec9e0d539f2a1c39b22de948edd0bca86da9f0aeec6e19309e49ae9eb03cfc2a0b103a1b3cdf901c6d3a09571eb95a148001901a1019a8db156e3ed2bb3b709001501a1011e0eb703001a01a10191010100000f8302000ec52be509860398a981ef9701f4ff818fc10180aa92efdf3aaab78ff122ffedeff70bd5a4cffd0af98bf3d909edd9dfe103d383fbf303a4c8cacb01c893fe9f72d9cec34d001a01a101a2f356e3ed2bddc508001701a101c501001901a1010f82010200000efd02000ecb2beb09860399d1c2d59901f5e48eb38f0180df8dd1d13ac2c0b0df238ea6d0b90bda8cf0930afdce8df709f1e2b6ef03d4c4d9fd03a5f692a501c8e6cb917388f9ad4e0019019e019be2fd56e3ed2befcb090017019e01cb01001a019e01fc01020000000ecf2bef0986039ac1edeec501f6a7c1f5c3018182b4e89d3ad2c6c6d32397f790e50bdda7daf70b80cfca8b09f4bdc6a303d5c598d903a6e9ece101c99dd3dd73a8c0c94a001a0198018dd956e3ed2bfbcf0800150198011d0ecf03001a019801f7010006019801d12bf1098601f6c99bd6dd01819488b3c33adac9d1cd239cdfb0fb0bdef590a90b8290a89509f5eb8dfd03d685b88703a7a3d9ff01c9b9988373b8a4973d001a019801a38756e3ed2c81d1080017019801d101001a019801f5010006019801d52bf5098601f78ccf99910181b7afca8f3aeacfe7c123a6aff1a70be28ffb8d0b8591e4a909f8c69db103d785f6e303a897b4bb01c9f0a0cf73d7ebb33d001a019801cde356e3ed2c8dd5080017019801d501001a019801f10100050198010ed72bf7098601f7aea8faab0181c98395b53af2d2f2bb23ab9891bd0be3ddb0bf0b86d2c2b309f9f3e58b03d7c6969103a8d1a1d901ca8be4f573e7cf813de4c7c51c8ae6ab10ecf0cd08e9e5d30481c5bd02b4908b019ce39156e3ed2c93d713a3810cb2eb06b6ab02f5e501e0a375bd35b320851c0ed70ad709cf0983038101e701a5694d372321150f0b07050301130eef01010195003b0101000100
      (by decide) ⟨877, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1367,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block69 (.nil))
      25 1916 0x118902000d832aa309861fb7a78eb68b12edfdef86ed08c9a1f8a68306a4d4cfd7cf02ede0d2e28101dbb9febae772f9e6e7f934a08be9b71facedbfa10ab9cf958b09e784ce8f08ea96b4c703a2ac9a8502f8dce6ed01e284bddb728c878d5f000501b5019fdae703001201b5018b8556e3ed27968317c0b50b000701b501c7e902000601b5018f2085210d8306001a01b5018801000608ed01852aa509861fbc90fc81bd12f0f0cab48b08cacab98c8506a5d098e6d902ee98e8aed701dbdbd89c81738bbab39f34a88ef4b11fb1d5dfb70abb9ccabd09e8c5ac9908ebc3fca103a2ecb9b302f996d48b01e2a798ed729dc9eb3de4c7c522a4fc8162001101dd018ba0b356e3ed279c8517c4830c000701dd01c8af02000501dd0141992085210d8507001901dd011185010100000803010201291c5d180303181304041610000000091a1b2d0101012315040b020c27000501010701b50100000d9d2abd09861393d192d2f308dab0c2d49d06b19b869bd102f3baebc6df01def08daab974dfa5bae73588b3f7e91febb8e1bf0acebdcb9509face959108fbe6d8d903a8efb1db02feccf2f301e5c7dec573efead357000501b301e5d6d303001201b301a0db56e3ed27e49d17efab0b000701b301b4bd02000b01b3019d01001a01b301dd01000508e901070081000da12ac109861399b6c9adaf08dd81c4a0a106b39298b9e502f4ab96e08b01dfb3c0eced7582ccd1b33598ba8ddd1ff589a1eb0ad1d8b5f909fdcfd1a508fec1e88d03a9eff0b702ffc0cdaf01e68d94e97492f08f59000501b201efcc8f03001201b201cbb756e3ed27f0a117f6c70b000701b201b5c102000b01b201a101001a01b201d70101000010d502000da32ac30986139ca9a4dacd08deaa8586a306b48de1c8ef02f4e3acace101dfd59ace877594a09cd935a0bd98d71ff9f1c2810ad3a5ebab09ff90afaf08ffefafe703aab08fe502fffabacd01e6afeffb74a4b2ed3de4c7c520f4c6ed66001101b2018de0e556e3ed27f6a317fa950c000701b201b68302000b01b201a301001a01b201d40102000010c502000dad2acd098613aae6edbce308e4f4c984ad06b8f7cf94a102f6fc98ac8f01e0fddbb48975ecc2959735c8cccfb92091fae2ef0adba8f6a50a86d485e10986d396a903acf1accb03829bdce301e7ddb7d574fc80c35e000501c4018dacc303001101c4018ecbcb56e3ed2894ad188c9b0c000701c401b8cd02000b01c401ad01001a01c401c401020000080310050420233518010a10000807da01b302000db92ad9098613bc9791cc9708ece7cde8b906bedd85eedd02f9cd99f89301e2c7f5fba576d6b7d8fb35f8df919520aeeca3f30ae4f9b6d10a8fd8ba9d098ee4c4c503aff2e8df0384f6ec9701e9addac175e590f758000501af01ab8cf703001201af01cbdf56e3ed28b8b918a1ef0b000701af01bbd902000b01af01b901001a01af01b201000507d5010dbb2adb098613bf89ecf9b508ee908ecebb06bfd8cefde702fa85afc4e901e2e9cfdcbf76e88ba4a13680e29c8f20b3d4c4890ae6c6ec830a919998a70990928c9f03b0b3888d0385b0d9b501e9d0b5d375f6d3d53de4c7c521b087d510ecf0cd61000d01df018fe18d56e3ed28bebb18a5bd0c000701df01bc9b02000b01df01bb01001a01df01af0101000019030119151b1302290e0e0301010114000501f101771207180c0c1005010101092205080b05011213000b01db01c52ae5098613cdc7b5dbcb08f4dad2ccc506c4c2bcc99902fc9e9bc49701e49290c2c177c0ad9cdf36a8f1d2f120cbdde4f70aeec9f6fd0a98dceed90996f5f2e103b2f4a4f30387d1fbcb01eafdfdad76cea1ab3e90ceb521c8edab10f8f2bd60000d01db0190cbf356e3ed28dcc518b7c30c000701db01bee502000b01db01c501001a01db01a101010000011d2b60061020110103060906010e0000000b0e051811270e021817010b050602011028000a04a2010dcd2aed098613d992a390c308f9fcd5e4cd06c8b0e185c102fdfef1f6ef01e598f7c7a97886fbc9f736c8fdfed920defee5cf0af4ffccc50a9edfe781099cac91c903b4f5a2ab0389b9b0c301ec88e9f57794aca33eb5a9bd21dcd8a31182f48561000e01af01a1ab56e3ed28f4cd18c5fb0b000701af01c0ed02000b01af01cd01001a01af019501010000000dd32af3098613e1eab5989d08fdf69896d306cba3bcb2df02ffa7b2dcf101e5fe84eaf778bbf6abe936e1879fc720edb7c6910af9e7ecdb0aa3a2819f09a0b4e8d703b6b680b5038ae6f89d01ecf0fbab77c8f4bd3ed0ede321ebc8bd118ab59b67000d01bd0191e1b556e3ed2986d318d0e50c000701bd01c2b302000901bd01200dd303001a01bd018d01010000090f08192f0c2915080e000701b201108502000dd92af9098613eac2c79ff70981efdac8d906ce9697dffd0380cff3c2f301e6e3928ec578f0f18ddb36f990c0b520fbf0a6d30afed08cf10aa7e49bbd079ee4b18b03b7f6debf01edd98ce177fdbcd73eecb28921fab8d71191f6b108e9e5d30481c5bd02b4908b0192a1bf56e3ed2998d918dbcf0cb2eb06b6ab03c3f901e0a375bd35b320851f0dd90ad709cf0983038101e701a5694d372321150f0b07050301131084010201ab002b0101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1367,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block70 (.nil))
      18 1664 0x60f0310081701051c0a030101181701021401021400000021020b0e1718140302111e01051426000c04fc01c729e709861ea6bfb6e0af12978cbab9e908a1e2e0b1c70687d9be93a302e0cbcae5ed01d3c6f9d6db6ee89b958532afafa0eb1e9cb5fa8d0a89bcd3af09b9eec7e342000701e201a4eda101f1fcc1c708000601e201d1859524d4e78313e7c79d0ab093830f000601e2019cbb01868aa171a4d525e1c7208fd716d49112000801e201b501000601e201e32085210cc706001a01e201f9010100002102191805250102022a07020a09031400051401111c031004030106290110020618180110000c04fd01c929e909861eaba9a4abe11299ff95e78708a38ba197c90688d587a2ad02e183e0b2c301d3e8d3b7f56ef9eee0ab32b7b2abe51ea19e9aa30a8b8a88e109bbafa5ed42000601b80193e58ccf01f2a387c909000601b801dcce9b24dad2cd13eadb930ab1e6cd0f000501b801ead69501869fcf71b6db25e7c9208fd716d7df13000701b801b7fb02000501b8013eed2085210cc907001a01b801f50101000001070081000ccd29ed09861eb4fcffc2c5129fe4ccc1c308a5dca2e3cd068acc99c0c102e1f48bcbef01d4ac86faa96f9d95f6f732c7b8c1d91eaaeedacf0a8ea4f3c509beb0e281079ee4b18b0394e5cbab01f2f093cd0184b2f4dd48f3e0a724e6a9e113f182ff0ab58de105cefaef02ebc9c90186caab71dae725f3cd208fd716defb0189000701e301b98702000601e301812085210ccd06001a01e301ed010100002e0113060a0e0c020a05131818020f04030112000000072f010969100d090a06180315010e2a000b01e301d329f309861ec3bac8a4db12a8bcdec99d08a9d5e595d3068dbef4eddf02e39cccb1f101d591949df76fd290d8e932dfc1e2c71eb9a7bb910a938d93db09c2f2fc9f08c9d0fbd70396a6a9b502edf0a99d01dbc3b2ab6ee7c5bd5a000501e301e9d7d503000a01e3019b9102000601e3018ab556e3ed2685d316e9e50b000701e301bad902000601e3019f2085210cd306001a01e301e1010100001f063d130202012e0408080103010101100000000301120f1b0c050e0202011808101603102a000a07c2010cd529f509861ec8a4b5f08d12abafb9f6bb08aafea5fbd5068ebabdfce902e3d4e1fec701d5b2edff916fe3e4a48f32e7c4edc11ebe8fdba70a94dac98d09c4b3daa908cafec3b10396e6c8e302eeaa96bb01dbe68dbd6ef9889b5b000501b501ef98c303000901b501e0fba703000601b5019fe356e3ed268bd516edb30b000701b501bb9f02000601b501a92085210cd506001a01b501dd0100050686010cdb29fb09861ed6e1fed2a312b487cbfe9508aef7e8addb0691ad99aa8702e4fda2e4c901d697fba2df7098df868132ffce8eaf1eccc8bbe90a99c2e9a309c8f5f4c708cf879abf0398a7a6ed02efd7de9501dcce9ef36fadd0b55b0005039c01ffdb8d03000901cc01e39be903000501cc0187dfed56e3ed269ddb16f89d0c000701cc01bcf102000601cc01c72085210cdb06001a01cc01d10101000003260f167510230c020705010c12000801d001bf02000ce52a8509861eeef3a2cb9d12c2c594e0ab08b5c2acabe506969786f5b902e7968ee3f701d7c0bc88e170f180febf33a7ddc5911ee4d1dcd70aa1c5f49d09d0b9caf908d5eb8181039ae8c3d302f1f980ab01ddfbe6cd70859e8b3de4c7c5239b9f65000a038501e6fcd703000501d00188cad356e3ed26bbe5178aa30c000701d001bfcf02000501d0013ff92085210ce507001a01d001be0102000003010107080a181701541d0718180c0d1016000702f201119b02000cf92a9909861f9f95eabd9112dfc0a6a4d708c2d7b4a7f9069feae28c9d02ebc7e6e2d301da91bdd4e572a1c4efbb33f7fcb2d51f94e49eb30ab1cc8a9109dfc0f7dd08e3b2ce85039feafd9f02f6bbc4d701e0d6f68171b4b9b75f000501b50185b4e503001201b501a09f56e3ed26f7f917aeaf0b000701b501c58b02000601b501dd2085210cf906001a01b5019a01020000000cff2a9f09861fadd3b39fa712e898b8acb108c6d0f6d9ff06a2ddbdb9bb02ecf0a7c8d501daf6caf8b372d6bfd1ad349085d3c31fa39cfef50ab6b4aaa709e48391fb08e7bba59303a1abdba902f7e98cb101e1bf87b771e981d13de4c7c5229598b310ecf0cd08e9e5d30481c5bd02b4908b018ae0a956e3ed2789ff17b9990cb2eb06b6ab03c6dd01e0a375bd40fb2085210cff0ad709cf0983038101e701a5694d372321150f0b0705030113118f010101b800210101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1367,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block71 (.nil))
      25 1879 0x19010f09150201111307020201121e050806050114000000101702041e1220101815020224000c039b018729a709861d8c8483f3ef11bab5cf92a907f7d2c6f18705e8e79ab0e302d2c697d0ad01cb90c1b09b6ab3a8abc530aeccc2ab1d82adf4cd09d68fa6ef0989d785a308968dd6fb03839d81e102dcd9f2a901e8ab818756000501bc0145dee3d52399f4c31382c9dd09fba0c30583d9e502dbe5fb0180dee16ce39524a187208fd715e0d128000701bc01a5f502000601bc01a32085220c8706001901bc011389020005039b01fb02000c8d29ad09861d9ac1ccd68511c38de19a8307fbcc89a38d05ebd9f5de8102d3eed8b6af01cbf5ced3e96ae8a38db730c6d5e3991d90e6d58f09daf7c785098e999fc1089a96ae890384dddfeb02de87ba8301e99ed38d5a000601df0181bee723abb7a1138c85bf0a809ba105869a9702dd938901819eeb6d99a724b38d208fd715ebbb27000701df01a7c702000601df01c12085220c8d06001a01df01fa010200000403026018390e13500c06050c00000024200e011517050c0c1503190c22000b07ef019129b109861da495a7ece911c8f397f4bf07fe9d8aef9105edd187fc9502d4df83cfdb01ccb982969d6b8bcaa48330d6dbf98d1d9ab795bb09de92b1e909919adbd5089cf1bdbd0385de9ec702defb94bf01e9ebdf9156000601bc0198d0f323b78eb51392adab0a83c2b50587efe302de86bd0181c9c76dbdb324bf91208fd715f2d727000701bc01a8d302000601bc01d52085220c9106001a01bc01f10101000012e302000c9729b709861db2d2f0ceff11d1cba9fc99088296cda19705f0c3e3a9b302d687c4b5dd01cd9e8fb9eb6bc0c585f530eee599fb1da8eff5fd09e2fad1ff0995dcf5f308a0fa94cb03879efcd102e0a8dc9901eadfb19760000601bc01bbac8523c8d193139be98d0a88bd93058ab09502dfb3cb018289d16df3c524d197208fd715fdc127000701bc01aaa502000501bc013cf32085220c9707001a01bc01e20102000012d102000c9f29bf09861dc5faa6fcc711dd9697b1910887b8d0b99f05f4b287e5db02d7e89ae8b501cea4f6bed36c8793b38d318ef1c5e31dbc90f6d509e9b0a7c7099bdfee9b08a6b0b3b303899ffa8902e290919101ebf9c99f60000501c00146e9d09d23dfffbb13a8b8e50a8f8bbb058ddbad02e19ab30182df896ebbdd24e99f208fd7168bf928000701c001acbd02000601c0019b2085220c9f06001a01c001d0010203000606de0112c702000ca329c309861dcfce8293ab11e2fbce8bcd088a89d285a305f6a99a83ef02d8d8c681e101cee8aa81876caabac9d9319ef7dbd71dc5e1b78109eccb92ab099ee1aaaf08a98bc2e7038aa0b8e502e383ebcd01ecc6d5a35b000601d00180e2a923ebd6cf13aee0d10a92b2cf058fb0f902e28de7018389e56edfe924f5a3208fd716939527000701d001adc902000601d001af2085220ca306001a01d001c6010200000501010828121e2d010202170c12000701e80112b502000cab29cb09861de2f5b8c0f311eec6bbc0c5088fabd59dab05fa97bec09702dab99cb4b901cfef9185ef6cf188f6f131bf8487bf1dd982b7d909f380e7f309a4e4a2d708aec1e1cf038ca1b69d02e4eba0c501ede0edab5b000601e701af86c1248384f713bbb0a90a9980f70592dc9102e3f4cf0183df9d6fa881258dab208fd716a1cd27000701e701afe102000601e701d72085220cab06001a01e701b4010200001e0e150d240304020318180b020213000803a001090331061315010101061e08100d0e0f000a04e6010caf29cf09861decc993d7d711f4abf29b810891fcd6e9af05fc8ed0deab02dba9c7cde501d0b2c4c8a36d94b08dbd31cf8a9db31de2d2f88509f69bd2d709a7e5deeb08b19cf183038da1f4f902e5defb8101eeadf9af57000501b90147c698cd248edc8b13c1d8950a9ca88b0594b1dd02e4e883018489f96fcc8d2599af208fd716a8e928000701b901b0ed02000501b9013deb2085220caf07001a01b901ab01000503a6010cbd29dd09861e8eae92e7b51288cef1d7d3089b989cb3bd0682efd0c7f102deb2dee6bf01d29eb8f0d96e8ff99cc732879fea891e84acd99f0a81b9c8b509b2aaf1b108badbe6f90390e3d0bb02e8f3f7d301f0bbe3bd57000601ed019797f724b7cd9113d7e3cf0aa7f1910f000501ed01e7fbf901859fbb70cab725c3bd208fd716c28b13000701ed01b4d702000601ed01b12085220cbd06001a01ed018d01010000230105131131010203111f0309030701010112000000120a080f061b1805192d090702020101102c000701c401010700810000000cc129e109861e9881edfe99128eb4a8b28f089de99dffc10684e6e2e68502dfa389ffeb01d2e1ecb38d6eb3a0b3933297a5fffd1e8dfd99cb0a84d4b39909b5acadc508bdb6f6ad0391e48f9702e9e7d28f01f188efc10184b2f4dd48aeaa8324c3a4a513de8bbb0aab98a505cefaef02e8efad0185ca9770eec325cfc1208fd716c9a70cb2eb06b6ab03b5e301e0a375bd3ec52085220cc10ad709cf0983038101e701a5694d372321150f0b07050301131285010101bd00290101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1367,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block72 (.nil))
      24 2061 0x1a082d131b0403160c0e021501010e0f000c089901ff02000bb328d309861bc1a68995bb10c0e3d2a6bd0be590a8c08707c0ada5b4b305c0a19bb7bf03f785b895ad02c08f8cbc9101c08987bdd764cdf1d1892dddcaf6a71bb893adb10992dbe4bb08cab895ff07dd9493b702ee92dcd502c9dc86bd01dbd884b366000501d70141f8e7d921a4ce9f11fe858109b5ea9f04e0d4a902c8eeb779ddd56dcfbd22a4b3208fd714c98527000701d7018ef901c9fb69e538ff1ced240bb30e001a01d701fe010005039c010f200208062f013002120201020d0009039c01d702000bbf28df09861bdea19ad9e710d293f6b5f10bf1c58bb8e307c8a0aa98bf05c686d291fb02c2e08e889501c1d3a284f365b7e794ed2e8dddb8831bd584eeb5099caca4e708d3bccabb07e5a5c1d302f19498e902ccb795f101ddbfa8bf60000601c501be9dfd21c7d3db1290fcc509bfdfdb04e5d58d02cbc8d37adde96ec2f122c8bf208fd714ded926000701c501929d02000601c501bb1ced230bbf06001a01c501d6010203000604f50114b702000bc928e909861bf6b2bed2e110e0d1bf98870bfbf188c88507ceeaee96c905caf0bfddad02c4f8fa87c301c2fbe2eaf56690898dab2eb5eceee51bed8e8fa309a4afafe108db80a0ed07ec89a89502f3d5b5cf02ced8b88701df8086c961000501d70142f88b9b21e4edcd12a0e09309c881cd04e9eb8b02cde9957bc8cf6fa38722e6c9208fd714f0df27000701d70194fb02000601d701ed1ced230bc906001a01d701b601020000092715030e03071701121d0316010e14000804f301b102000bcb28eb09861bfb9cac9e9310e3c49ac5a50bfdf9eeb1bf07d093aefccb05cbec88ecb702c5b18fd49901c39dbccc8f66a1dcd8d12ebdeff9df1bf1f6afb909a5fce59308dcc0fef707edb6efef02f495d4fd02cf92a5a501dfa6cccb60000601c10183d4a121ead99712a3f48909c9d59704ead5f102cea2ef7bddfd6fb6a522eccb208fd714f4ad26000701c10195c102000501c10139f71ced230bcb07001a01c101b001000504f301a502000bcf28ef09861c84f087b4f710e9a9d19fe10c828bba84b307d2e4b0c8cf05cde39b8acb02c6a1baedc501c3e0f08ec366c583ef9d2ecdf68fd31bfbc6efe509a997cff708dfc2bb8b07f091ffa302f59693d902d085ffe101dff3d8cf60000601df019ae6ad21f6b0ab12aa9bf509ccfcab04ecabbd02cf96a37c88d96fdce122f8cf208fd714fbc926000701df0196cd02000601df018b1ced230bcf06001a01df01a4010200001908100c24130103011818020c03020401011218000501d701010700810000149f02000bd128f109861c89d9f580a910ec9cacccff0c84949feded07d48cf1aed105cedee499d502c6d9d0ba9b01c482c9efdd66d6d7bac32ed5f99acd1c80af8ffb09aae585a908e183999507f1bfc6fd02f5d6b38702d0bfecff01e09a9ed167000601d301a6afb321fc9bf512adafeb09cecff504ed96a302cfcffd7c9e876fefff22fed1208fd714ff9726000701d301979302000601d301951ced230bd106001a01d3019e0102000018022d2e191a080a020b0a100007069901149302000bd528f509861c93add0978d10f281e3a7bb0c88a5ebc0e107d6ddf2fad505d0d5f6b7e902c7c9fbd3c701c4c5fdb29166f9fed18f2ee5ffb0c11c89ffd0a709adfff08d08e484d5a907f49ad6b102f6d6f1e302d1b3c7bb01e0e7aad561000601c101bdc1bf2287f38912b3d7d709d1f78904eeebef02d0c3b17cc8e37096bb238ad5208fd71586b326000701c101989f02000601c101a91ced230bd506001a01c1019201020000148102000bdb28fb09861ca1eb98f9a310fad9f5af950c8ec09cfd8f07dad7b5acdb05d3c8d1e58702c8f2bcb9c901c5ab8ad5df67aef9b3812efe88d1af1c98b8b0e909b2e890a308e8c6efc707f8a3adbf02f897cfed02d2e18f9501e1dafcdb66000501c10143e09cd12299b5e712bd93b909d6f1e704f1aca102d1f0bf7d88ed70d095239cdb208fd715919d27000701c10199f102000501c1013ac71ced230bdb07001901c10114800102000013df02000be7298709861cbee6aabdcf118c8a99bec90c9af4fff5eb07e2caba90e705d9ae88bfc302cbc3be85cd01c6f5a59cfb6898eef6e52fae9b938b1cb5a9f1ed09bcb8d0cf08f1cba4830880b4dbdb02fb998c8102d5bc9ec901e3c2a0e767000601be01a5d2f522bcbba312d08afd09e0e7a304f6ad8502d4cadb7e898171c3c923c0e7208fd715a6f126000701be019d9502000601be01831ced230be706001a01be01de0100050391010bf3299309861cdbe1bc81fb119dbabdcdfd0ca7a9e2eec707eabdbef4f305df93bf99ff02ce94bfd1d101c8bfbfe4976982e4bac92fdeadd4e71cd29bb2f109c68990fb08facfd8bf0888c689f702fe9ac89502d897adfd01e5a9c4f35d000501d30144eb899922dfc0df12e382c109eadcdf04fbade902d7a4f77f899572b6fd23e4f3208fd715bcc527000701d301a0b902000601d301bf2085230bf306001a01d301bd01010000100504011805132e020a0e24020901011016000701c00113a902000bfb299b09861cef88f2afc311a985ab82f507efdfc28cfb05e381e3d6a702cff59684a901c9c6a6e8ff69c9b2e7e12ffeba80cf1ce5bcb3c909ccbee6c30980d2d0e7088dfca8df03809bc5cd02d9fee2f501e6c3dcfb0184b2f4dd4599adb122f6ef8712efd29909f1ab8704fed98102d98bdf7fdecd7383f523fcfb208fd715cafd0cb2eb06b6ab03a2d101e0a375bd3be72085220bfb0ad709cf0983038101e701a5694d372321150f0b070503011313a8010201b900290101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1367,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block73 (.nil))
      22 2225 0x3010402011109181206541a081a0a0c04171213000706a50116e5020004000601fc011ab0beb1bfdf0fe9f29dd9b90ba788b9e4bb0798ee8dbff705a3a689f39303e2adbdf6e924000601d80102a1b4f1fabf06000601d2010183c6cb899106000501cc013db280f39905001901c70105039b010a01c20102b4f6e5d905000501bd0101bdd988ef01b9add6cf0196bbddd50187bfcfbd1400050681013d01a4012e0af703001a02fd01e4010bb3024f91bb94bf9d0af72897098602b2fa84bffd01b89682d9cb60bca5fe952beceeaddb1aa7dbe89d08e2c9a2df089da28fd307b4bdacab02df8baff102bc94b9b901d2d3cff75fe098d93f9dd8a51ff5b2f3119fafad09849ef304c7d0b502bbabab74dcf1698eb920eff7208fd713dce108fbcf05e4c302fec57e000501d90136d31ced1e0af707001a02f101b2010400000006000601de011ac8cfd5b8d90ff8afe6bbcf0bb1b4b6f3dd079fb8d1be8105a88ff7bec503e5e6e7d19f02b592f0bfab02a3bdd7e3f901b9bec3bfcd0184bef9adb73c000501a2013dea96bfef050019019d01079ee4b18b05004c019801280b8103001a038001b9010b9f024fd9ef80aa8b0b8128a109866194c7f6d32c94fde4bd1abfe5898b08eaccadd908a4e5e68507bba192ed02e1ccccd702beb5dbcf01d494ae8160b7e6af3fd7c5c32092cce511af92fb098cc0e504cbe6b302bdcbed75c7d769eecf218e81208fd713eee70983e905e4c30381a372000601e801851ced1c0b8106001901e8010b9c010300000802260c0c1701181802020f0213000d0adb018f28af09861aeab4d4c8b7108cd2e5f8a10bbff1ffd5f307a8d497888f05aef0f7a88b03ead0d59cd102b89c87d88502a6b0b3919701bbaab7e8830185e7ba93b962909185dd2ccd93b1931ae1beeaa508f5eaa3b708afaaf8cb07c4e088e302e58ea89902c1cad8a101d6a2988f6e0006028e01a8c4ed20bbbdeb11c59eb5099889eb04d1d1fd02c0dfe376dd9966dad921b88f208fd7148889098fa705e4c303858d2f0006028e01cb1ced260b8f060019028e011681020005028e0101290108742d1d1402020a00050acf011807050f0903150c0c140d2703160e00081601060d0f15032e1a0b0d020a0502060e000c08cd019328b309861af488afdf9b1092b89cd2dd0bc483cba8e707aba598d49305b0e889c69f03ec81998dcd02b98cb2f1b102a79aa8d4fb01bbedebaab7018697ccd59562b3b89ca92cdd99c7871aeb8faad108f9858e9b08b2acb4df07c7bb989702e68ee6f502c2beb2dd01d6efa4936e000601d101bfd6f920c794ff11cbc6a1099bb0ff04d3a7c902c1d3977787f566dad921c493208fd7148fa50992cb29000501d1019901000601d101df1ced260b9306001a01d101f1010103000605830115eb02000b9528b509861af8f29daacd1095aaf7fffb0bc68cb192a107accdd9ba9505b1e3d2d5a903ecd9bb868b02b9c4c8be8702a7cfa3b6ed01bc8fc58bd162c58be7cf2ce59cd2811aeff7cae708fad2c3cd08b3ed92e907c8e8dff102e6cf86a302c2f89ffb01d795ea956d000601cd01cb9fff20cd80c911ceda97099d84c904d492af02c28cf1779da366dad921ca95208fd71492f309949d05e4c30386df2f000601cd01e91ced250b9506001a01cd01ea01000501cd01db02000b9928b909861b82c5f8c1b1109b90aedab70bca9dfce59507af9edb869905b3dae4f3bd03ee89fef78702bab4f3d7b302a8b998fad101bcd2f8ce8562e8b2fe9b2cf5a2e7f51af9c88b9308fdedaeb108b6eecefd07cbc3efa502e7cfc4ff02c3ebfab701d7e2f6996c000501cd0140e2b28b20d8d7dd11d5828309a0abdd04d5e7fb02c380a577c7ff66dad921d699208fd7149a8f0997c105e4c30387eb30000501cd0137fd1ced250b9907001a01cd01da0102000015c502000b9f28bf09861b9183c1a3c710a3e8c0e2910bd0b8aea1c307b3989db89f05b6cdc0a0db03f092e4e0c102bbddb4bdb502a9d889a0a701bdb885f1d3639dade08d2d8dac88e31b8880ebd50982d5cec708bbb0e99b07cfccc6b302e990a38902c599c29101d8d6c89f72000601e401858d9d20ea9abb11debde509a5a6bb04d8a8ad02c4adb378888966dad921e89f208fd714a4f9099cb705e4c30389bd2f000601e4019b1ced250b9f06001a01e401c4010200001c05031602170126053502111100050101011202000509010107008104000601f201a728c709861ba4aaf7d18f10afb3ae97890bd8dbc5c7ab07b8baa0d0a705babbe4dd8303f2f3ecc2b902bdbe8af08d01bebeecf6bb63e3fc8da52dadb8b4cb1b9ba1ecad09898ba48f08c1b3e1c307d582e59b02eb91a0c102c780f78901d9f0e0a762000601f201b3b1b52181c8e311eb8dbd09abf4e304dbd3c502c6949b78ddc166dad92280a7208fd714b3b109a2ff05e4c3038bd52f000601f201c31ced240ba706001a01f201a7010100000a0b03210d02011602170c0d170e01050501120000001313071b0f1d04150318090507040e2a000a03a6010bab28cb09861badfed2e7f310b598e4f1c50bdced919a9f07bb8ba29cab05bcb2f6fb9703f4a4b0b3b502beaeb689b901bf82a0b8ef6487a3a3f12dbdbecabf1ba4f2acd9098ca68ef308c4b59dd707d7ddf4cf02ec91df9d02c7f4d1c501dabdecab63000601db01cac3c1218d9ff711f1b5a909af9bf704dda99102c787cf79889d66dad9228cab208fd714bacd09a6a305e4c3038ce12f000601db01d71ced240bab06001a01db01990101000023020b141b02191b110103010c12000701cc01159302000bad28cd09861bb2e8c0b3a510b88bc09ee30bdef5f783d907bcb3e382ad05bdaec08aa103f4fcd2abf302bee6cbd68f01bfa3fa9a896498f6ef972dc5c1d5b91ba9daccef098df3c4a508c5f5fbe107d98bbca902ecd1fecb02c8aebee301dae4b2ad0184b2f4dd41d68cc721938bc111f4c99f09b0efc104de93f702c7c1a9799dcb66dad92292ad208fd714be9b09a7f505e4c3038da701c9fb69e538e11ced240bad0ad709cf0983038101e701a5694d372321150f0b07050301131592010201c500250101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1367,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 156 0x108f0201000010870206120213051c10041302033309070501100510851d00053f01ff0100050601e70100050601df0100050601db0100050601d70100050601c90100052101bd022301181817011601012b08040507020410050fbb020300000faf1c00050601a5010005060193020100000f850700050601ff0100050601f90100050601f70100050601f3020100000ef102010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1367,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block75 (.nil))
      35 313 0x11fb0203021813050407011d062f0f0f00084801f70205021d14240b011825070201010f00073201ef0100053201e30221112111100e01011814040d04081000061601df0222023c0c08010f100806110e0b010e0502000011d51700053c01c1020e01121c140675020104101c02170e0511bf1400051d019d020602010102031503180b0b5e0a060b07360d1205119b0203000011931e000506018b0201000011870700053301e10204041a221818121a010c030506020e0510df021504031602152a021f041408040109010101120504000010d92e00050601d70100050601c70100051f01b5021601010d0c0a1511090e013214030e0510b30203000010b30201000010a30226080210082d010101350a0402010230000618011097021506100915020712150d260d070301011005021600430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1367,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block76 (.nil))
      36 306 0x14b502151b070c1102200217011d0e02040e0514b11500052101a70201000014a102010618120618060e03010c24021003041005149f1c00051b019502130213220c0c1404060f1b0211020301100514930203000014851c00050601e10100050601c10201000013ab020d02090d020b3d180c0c02040c030301100513a902030000138d0215061702042c090806010c21030904080301123600051a01ff0100051a01f5020d0b25111008061504170e0c0c0f00054501e50100050601d30100050601c90100053901b702270a1812190202012d08090303021000053901b50203000012af020b0a040318182f010817100d0109010210050200001291020100001289021206040f051c0a0e1302032d140501021005128702090b010219083d032e020d0407010e05044c00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1367,2,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block77 (.nil))
      30 390 0x17e102131e15020116281f03050d0303010e0517dd0203000017bb020e0405010c020a1541071b1203010201100517b90205182c04100306011503180214030e0517b70205000016e90218021101181d01090b2101130c0516e50203000016bf02010000168502061d2419171206011802070801030202100516837b00054801f7021d01041a160211011b02012d05140102100515f3021e0a2617010c0c1107020b0103010601100504000015ef021a021817190f02011408190106060904100515ed4300052301df0100050601c90201000015ab02052004600b0609050a0104030c0515a918000531019d0212030502302e010111030f0d0904050710050200001597022e02150201081f08010c022f010b0e05159302030000158302360611060f0a1701120519040e0501011005158102011e0b250e0303010a01101a16010e0514ff0205000014db02081830061001011602130505070d0e0514d70203000014bb020f0a16021106191503110403180b04060202120514b90203019200390101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1367,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 217 0x1091022c0412061103040724020316021818011005108f020300001087020e1a2b050c1601011821030a02010e0510853000054101ff0100050601e70100050601e10100050601db0100050601d90100050601c90100052301bd021b011c0b0c0111071206181701090d01010112050fbb020300000faf1e00050601a7010005060195020100000f850700050601ff0100052101fb020f010c290708100c080201240c010b0e10050ef91600051f01f9020100000ef50207140c1a0a11020101032c1507010e050ef3020300000ef302012200430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1367,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block79 (.nil))
      35 344 0x11fd020713040c0c151506010a0e21091000095b01f90207180c31080101010729090d02010e1100052d01f102230218180c240711040e02030e00056601ef0100054d01e502050101181804140d221909100c0f00051801e102150301332207021d10070a070203030112000501cb0111d50200053a01c102560602010101041413040a0705020101100511bf16000519019d021c18220b0a0801010730031401010e05119b0203000011931a000506018d0201000011890700054201e10202051f2e02301107080306080c0510df020a1c080807280118180306030c010e0504000010db026b0306122819291814050a0510d93700052501d70100050601c70100051f01b5021201150a0f03040f6134180513010e0510b30203000010b30201000010a3020a0f0419070f1f0101180a0e090b0330000618011099021a0101302904031815050707010402021005021600430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1367,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block80 (.nil))
      36 336 0x14b502150b1818180f0702180d05050a040b01100514b11700054701a90201000014a30207122912025c19010217141e0c0514a102060a02063c05070f39090f010c05149f020500001497020414200f012d03110721030109030e0514930203000014854800050601e30100050601c10201000013ad020c1232111d013a070203010101010e0513a902030000138d020b0216262102190b0a05070409030e3000052001ff0100052001f502660b0105012f190e181b050209070601011300075801e70100050601d30100055201cb020f0a012d03181601241706090c0512c91200051b01b9020d0718080e185a1a04021f1a02030a01100512b50203000012af021b05180609081911050119100b060a0203011205020000129102010000128902100c0e1a08060a0817011811091006011005128702100804102004211f150302070e020e05046300450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,false⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block81 (.nil))
      30 431 0x17e302171619222f01180a0402050201010e0517e102071f0307020c087404022e0f03090e0517dd0205000017bb020402182e020609020613200f07010e0517b90208051108150201420618090d01020e0517b70205000016e9020e1106010214771b270801010c0516e50203000016bf02010000168702140718126217050a0d1905050603050110051683018c00054a01f70222020c0230110402150e170609010e0515f3021906171a1f0e02072507070b02010101100504000015ef02010116031107164a2a04020f09170102080d0101140515ed4500057101e10100050601c90201000015ad02070106110502181602601701062a15010201120515ab0210080830231f05011809010601010601100515a902050000159f0211071804110201301503180207050207010112050200001597020105011f010808290433090801070e05159302030000158302110402230e18080906151c1107010e051581020c080620050b18140301182107020601100514ff0205000014db020c011e12270701011709100904090201100514d70203000014bb023c187d120f140a0d080514b9020301c400390101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1361,1,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 1831 0x10700810feb02000df72b910986148ad0d6ef9f0990bbf8f8b106d8f09cfab50385bed2fdbb01e9d8e4febd7ab4cda3e337d28bedad21b1a0db9b0b90b5c9890ab8bd89f545000601ab01bdbf83a701f1e1e3ef09000601ab01d292e122c4e9d911add6c90b000e01ab018ea756e3ed29f2f71991e10b001401ab01f701001a01ab01ea0100050cb5010dfb2b9509861490b2ed848309938bbd998d06dae6a4ac810386aebf88af01ea9bf2d1e97ad7e0cfb737e289819921baebe78f0b93cecd850abbbcedc13d000701a801bef9eb01f2a79a9308000601a801e4b5fd22cedf9511b2d4c50b000e01a801b8eb56e3ed29fefb1998fd0b001305c7010dfb02001a01a801e501000508c301e302000dfd2b9709860994b39fa9bb06dbe1a884e70386e6b58de901eabdb9bbbf7ae9aaa5a137ea87cb8f21bfd1ad890b959b8f830abcfcdfa73a000601d101befef58d01f2c9f5a509000501d1013fedc7cb22d3d9f311b593c30c000d01d10194ce8d56e3ed2a84fd199ccb0c001301d1010dfd02001a01d101e201020000241713181401020c0d1205040c070214000505de01160303021104031305141b3118010e0f000b05cc01892ba30986099ca1ec8bcf06e1c3be99cb0389b5f9aec501ec86e2b5c37bd2e4a89d3899ff86d321dcb2d0e50b9ee69af70ac5fc8a8b36000601a501c1fed8d901f49a989109000601a501a4b19f22f1baa711c48db70b000d01a50195cdd956e3ed2aa98909001701a5018901001a01a501d301000601a501932bad098609a2e8d6ddb506e6aad0d5c9038bcdc7c9e701edaec4c5f17caad4d5af38c1f7f8a121f4aeaec70ba6e4e4ed0acdbbc389079adbd9fd03c4bec18301f5c7dfeb0183e8c3db40d289a5238a9ffd11d0c8ad56000d01a90196b88356e3ed2ac79309001704a5019301001a01a901c701000601a9019f2bb9098609aad7a3bfc906ec8ce6eaad038e9d8beac301eef7edbff57d948ed8ab38f1efb3e522918fd2a30bb0aff0e10ad6baeded09d3f88db303c7bea4cf039bfdaf9101c39ad8eb70ade9f94e001901a90197b7cf56e3ed2aeb9f09001701a9019f01001a01a901b901000606e101a72bc1098609aff6ac818106eff8f5cdc5038ffce480ab01effe88e6cd7ddab5afd33991e9dbbd22a4a5ea8b0bb6e1f8d90adcbab58509d9aeac9b03c9be91d7039de4e48901c488ac9370ecf8b14e001901d301988cd756e3ed2b83a709001501d3011f0ea703001a01d301af010100001702011812031b1502012a0105031301010112000000160101010301012e1911031d0f200101102c000a09f5010eb72bd1098606f7d19393f50393bc94abfb01f28abfb3fd7ee782dea339d1deaaed22cad299db0bc3c688c90ae8b9c3b509e49ae9eb03cdbdebe703a1b3cdf901c5e3d2e371eb95a149001901a60199b6e756e3ed2bb3b709001701a601b701001a01a6019d010100000f8f02000ec52bdf098606feaead81bf0396c3ced29101f3f5af97d77fe286b7893a89d4b0a722ec9983b10bceddd6bb0af2f8dfff09edd9dfe103d0fdcad503a4c8cacb01c7a3c4c972d9cec352001901a1019acbd556e3ed2bddc509001501a1011e0ec503001a01a1018e010200000f8902000ecb2be509860397ebb0e2bf01f4da83d4d9018096e3b8c73aa1d08e8922fac9d59f0bd3c39cb50af7b8b5b109f1e2b6ef03d2bdbcbb03a5f692a501c7f5e3877388f9ad4d001a019e018bbb56e3ed2befcb080017019e01cb01001a019e018801020000000ecf2be909860398db9cedb301f59d91a8850180b9f6e49b3ab1cda1f5238494e1930bd6dca0b10afab898fd09f4bdc6a303d3bdb2ff03a6e9ece101c8acccdb73a8c0c94a001a019e01b5ff56e3ed2bfbcf080017019e01cf01001a019e0183010006019e01d12beb098603999392f2ed01f5bed891db0180cbc0ba853ab9cbebeb2388faa78d0bd8a8e2af0afbf88ae309f5eb8dfd03d3fdaea103a7a3d9ff01c8c881c573b8a49743001a019e01cba156e3ed2c81d1080017019e01d1010019019e010f81020006019e01d52bef0986039a82fefde101f681e5e5870180eed3e5d93ac9c8ffd72392c5b3810bdbc1e6ab0afef7eeaf09f8c69db103d4fda4e503a897b4bb01c8feeb9973d7ebb34300190198019bf5e556e3ed2c8dd50900150198011d0ed503001a019801fd010006019801d72bf1098601f6a3accedd0181809dbbc33ad1c7c9cd2397aaf8fb0bdd8ea8a90b80b7e09509f9f3e58b03d5bda08703a8d1a1d901c99aa08373e7cf813d001a0192018b8756e3ed2c93d70800150192011c0ed703001a019201fb0100050192010ee12bfb09860181d88de8d53af9c0bb9b23afa6d6dd0be58cf29f0b87f799930a80d7cbcd03d7fd88b103aaf2c3ef01caa3a89574b6c1873dc1ecb31bfb82dd10e3b4eb08e4eaf503ffa4fb02b2e2fd019cf5b156e3ed2cb1e11398970cb2eb06b2dd02f49301dfa574fb35951ff31b0ee10ad109cf0983038101e701a5694d372321150f0b07050301130ef10101018f00370101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1361,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block83 (.nil))
      27 2133 0x119902000d832a9d09861fa5d2e1ccfd12e3b1d494cb08c4b9bdc3c506a190c6dc9902ec9394c19701dabed98dc172b99cb1df3482deadf11f9b9f81f70ab3dfd5fd09e1c3c1d908ea96b4c703a0c195f302f8dce6ed01e284bddb71cbfaab5f000501b8019fdae703001201b801bcf356e3ed27968317c0b50b000701b801c7e902000b01b8018301001a01b8019801020000119502000d852a9f09861faab9f488fb12e6a2df9efd08c5e19fd3f306a28bcab4ff02eccb8ac6d101dae09ff79772cae687c9348adcf7e71fa084c7f10ab5ac97fb09e383b3bf08ebc3fca103a181919502f996d48b01e2a798ed71ddb39d3dc1ecb322a4fc816c001101b8018ad29556e3ed279c8517c4830c000701b801c8af02000b01b8018501001901b801119402000501b801ed02000d9d2ab709861fe48fd1d8e31388efe49bd508d5beb9989b06adcff6dec702f1ea93888901ddf2f1eb9f749dda8dc134eacbeeef1fd9c78fa90ac8c2afe309f582898708fbe6d8d903a780d8ad02feccf2f301e5c7dec573aeddf55e000501b201e5d6d303001201b201d1ad56e3ed27e49d17efab0b000701b201b4bd02000901b201210d9d03001a01b201ec0100050d9401e702000da12abb0986138ed1fab0b908d88dfdb8f706afc5fe909302f2d9ff92fd01deb5ffbecb74c0edb99534fac982db1fe3929b9d0acbdbb3df09f881ecd308fec1e88d03a880cef102ffc0cdaf01e68d94e973d1cfd958000501af01efcc8f03001101af018cfbf156e3ed27f0a117f6c70c000701af01b5c102000b01af01a101001a01af01e60100050ebd010da32abd09861391c385baeb08d9b5dfc9a506b0c181e8f902f391f598b701ded7c6a8a174d2b78eff3582c7ccd11fe7f7e1970acda7f5dd09f9c1deb908ffefafe703a8c0ca9302fffabacd01e6afeffb73e388cb3dc1ecb320f4c6ed5d001201d701919356e3ed27f6a317fa950b000701d701b68302000b01d701a301001a01d701e30100050986010405240c2d2509110304060c000000080a0612060b130c1e18101404090e1e000b068501ad2ac70986139ff8bceee508dffcca9b8b06b5a894a4f702f5a9c3b3d901dfffa8b8cf75aaa7bc9135aac0be9f1ffff3bef90ad5a6bfd30a818197b70986d396a903ab80b2bd03829bdce301e7ddb7d574baa58554000501c6018dacc303001101c6018dfbbd56e3ed2894ad188c9b0c000701c601b8cd02000b01c601ad01001a01c601d301010000020b0201011231017b1a30010c12000704c00110c102000db92ad3098613b19effad9108e7eb96fd9f06bb8aaab9db02f7f987d4b501e1c8d1b2d37693e1bf8d35dab7f9e3209cd4e2d50adef1cbc70a8a80c29b098ee4c4c503ae8096890384f6ec9701e9addac175a2fab159000501b301ab8cf703001101b3018efb8956e3ed28b8b918a1ef0c000701b301bbd902000b01b301b901001a01b301c00102000001070081000dbb2ad5098613b4908ab7c308e992f98dcd06bc85ae92c102f8b0fdd9ef01e1ea989ca976a5ab94f735e2b6c3d920a1baa8cf0ae0be8dc50a8bc0b4810990928c9f03aec091ab0385b0d9b501e9d0b5d375b4b3a33dc1ecb321b087d510e3b4eb6b000e01af0190ab56e3ed28bebb18a5bd0b000701af01bc9b02000b01af01bb01001a01af01bd010006038c01c52adf098613c2c5c1ebbd08efd9e3dfb306c0ecc0cebf02fac8cbf59101e391faacd776fd9bc289368aafb5a720b9b686b10ae8bcd7bb0a92ffecff0996f5f2e103b0fff9d50387d1fbcb01eafdfdad768bcfdd3deddac321c8edab10efaffb60000d01dd018ffad556e3ed28dcc518b7c30c000701dd01bee502000b01dd01c501001a01dd01af010100001202011902241d021421021201040e0000001905090f0a0e18130203240c0f0103030201122a000a06e8010dcd2ae7098613ce89ee958508f4f8eca0eb06c4d8cfb1d702fca8a48af901e49895d3af77c3c299b136aaa9dcff20cccc9e990aeeeedfb30a98ffb497099cac91c903b2ffe6dd0389b9b0c301ec88e9f576d1b3a53e92a0fb21dcd8a310f9abf361000d01aa0190cfdd56e3ed28f4cd18c5fb0c000701aa01c0ed02000901aa01200dcd03001a01aa01a301010000000dd32aed098613d6dd8fb49b08f8f092d1f506c7c9dabc8902fdd0869ba701e4fcea90b177f89f9aef36c2a5bae120dafcf0870af3d4a5ad0a9dbf89c943000601ad01b4bfd8c301ecf0fbab7785ddfb3eadd5e521ebc8bd1180e8ed19000e01ad018fc356e3ed2986d318d0e50b000701ad01c2b302000b01ad01d301001a01ad019b01010000109302000dd92af3098613dfb0b0d3b108fce7b982ff06cabae5c6bb02fef7e8abd501e5e1becdb378acfc9cad36daa198c320e9adc1f50af8b9eba70aa1fedefb46000601ad01b5ffcaa901edd98ce177ba88d13ec98acf21fab8d71188a5e719000d01ad0191cfa956e3ed2998d918dbcf0c000701ad01c3f902000b01ad01d901001a01ad019201020000108b02000ddf2af9098613e883d1f2c70980dedfb48906cdabf0d0ed03809fcabc8301e6c6938ab578e1d99deb36f29cf6a520f7de93e30afd9fb1a10aa6beb4ad46000601ad01b7bfbc8f01eec19e9777eeb3a73ee4bfb92289a8f1118fe2e119000d01ae01928f8f56e3ed29aadf18e6b90c000701ae01c5bf02000b01ae01df01001901ae01108a010200000ff302000df12b8b09861481fdb5d089098cc4d2c7a706d5ff91f083038496f0ed8d01e8f490c1bb79fff0a2a537ba908fcb21a2f089ad0b8bd0838f0ab3fdb4c3079adbd9fd03bbff91c101f0f9d2b90183e8c3db3fb6ddf722b5f9bf11a699cf08e4eaf503ffa4fb02b2e2fd0193cec156e3ed29e0f11986f70cb2eb06b2dd03ca9101dfa574fb35951ff31f0df10ad109cf0983038101e701a5694d372321150f0b07050301130ff2010201b200330101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1361,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block84 (.nil))
      31 2400 0x11060124051314044502010210070e0000000d0f01050330131706230d010c1f000b13a201a329bd09861dbefbeb8ddd11d8fdc0a1eb0885c4d7b2a505f2ff95b5f902d796f2bbb701cdf491bda16bedcc99ff3183a2d1d11db594e49709e786f6dd0999c8ebb908a98bc2e70388c2f99302e383ebcd01ebc1e2a556000601c00180e2a923d7c59913aee0d10a92b2cf058cc0df02e28de70182c0936edfe924f5a31ffdd116939527000701c001adc902000601c001af1ff3220ca306001a01c001d90100080bdf0112c702000cab29c509861dd298b4fdd511e4c1eccbb3088ae3dff3dd05f6eba4999102d8f6cad19f01cefaace3f96cb3f2f1a731a39cf9a91dc8aafbff09edb8fed5099fc8b2d108aec1e1cf038ac2e69b02e4eba0c501ecdba3dd5b000601b901af86c123eee6b113bbb0a90a9980f7058fea8702e3f4cf0183959b6fa881258dab1ffdd116a1cd27000701b901afe102000601b901d71ff3220cab06001a01b901c601000607b601af29c909861ddbe6d9f5d111eaa482e097088db3a494b905f8e1abcadd02d9e6b6dc9301cfbdbab7a56cd7869cfb31b39a8d951dd1f687f309f0d282d109a2c8969d08b19cf183038bc2dcdf02e5defb8101eda884b956000501b90147c698cd23fab6fd13c1d8950a9ca88b10000501b901e4e8830183bfdf6fcc8d2599af1ffdd116a8e913000701b901b0ed02000501b9013deb1ff3220caf07001a01b901bd01000607b101bd29d709861dfdb8db99c311febbd0a8f50896c9d386fb05ffbec5b8a702dcedf182a901d1a8aa9aff6dd289f5e131eb9092cf1df3bcf1c909fbe9d0c309ad87b2e708badbe6f9038f82bbcd02e8f3f7d301efb4d6fb56000601bc019797f724a3918713d7e3cf0aa7f1910f000501bc01e7fbf90184d4cd70cab725c3bd1ffdd116c28b13000701bc01b4d702000601bc01b11ff3220cbd06001a01bc01050eec01129702000cc129db09861e87878091bf12849de6bdd908999997a7d70681b4cce9f302dddddd8d9d01d1ebb7eeab6df59da1b531fb8da6bb1dfd87fdbd09ff82d4bf09b08796b308bdb6f6ad039082b29102e9e7d28f01f081b7d75b000601b701aeaa8324aee1d313de8bbb0aab98a50f000501b701e8efad0184ff9170eec325cfc11ffdd116c9a713000701b701b5e302000601b701c51ff3220cc106001a01b7019601020000128b02000cc729e109861e95bcb7c5b9128cf187dcef089d90bdd8e10684a5d7f4a502df85bf9dcb01d2d08cabad6ea9faa2f3329389849d1e8bb8cfab0a83e89ab909b4c6ebe54c000601d10191c2a3f701f0f4c8e109000601d101d1859524c09ac513e7c79d0ab093830f000601d1019cbb0185bef771a4d525e1c71ffdd116d49112000801d101b501000601d101e31ff3210cc706001a01d1018a010200001502191815030f020101040118180c0b0101121800070aa801128702000cc929e309861e9aa3ca81b7128fe292e7a1089eb89fe98f0685a0dbcd8b02dfbdb5a38501d2f1d395836ebbc3f8dd329b87ce931e909e95a50a85b4dcb709b686ddcb47000601b40192829f9901f19af98f09000601b401dcce9b24c682eb13eadb930ab1e6cd0f000501b401ead6950185d49971b6db25e7c91ffdd116d7df13000701b401b7fb02000501b4013eed1ff3210cc907001901b4011286020006079201cd29e709861ea3f1eef9b31295c4a8fc8508a187e489eb068796e2fed702e0ada1adf901d3b4e0e8af6eded7a4b132ab84e1ff1e99e9a1990a88cde0b309b986c197079adbd9fd03938295dd01f1e7d9eb0183e8c3db48f3e0a724d1d3b713f182ff0ab58de105cbe6f902ebc9c90185fedd71dae725f3cd1ffdd116defb7e000701b501b98702000601b501811ff3210ccd06001a01b501fd01000508f4010cd329ed09861eb2a7a6adad129e97ca9b9b08a4ff8abaf5068a87ee898902e1d583bea701d499b5a5b16f93b4a5ef32c380bfe11ea899f3870a8db3a6ad09bdc696c908c9d0fbd70394c287c302edf0a99d01dbc3b2ab6ea9a4fb5b000501b901d68fa303000a01b9019b9102000601b901bec356e3ed2685d316e9e50b000701b901bad902000601b9019f1ff3210cd306001a01b901f10101000001070081000cd529ef09861eb78eb8e9ab12a188d5a5cd08a6a6eccba3068b82f1e1ef02e28cf9c3e101d4bafc8f876fa4fdfbd932caff89d71eacffb9810a8effe8ab09bf8688af08cafec3b103958282e502eeaa96bb01dbe68dbd6ebadded65000501b801dbcd8503000901b801e0fba703000501b80186d3e556e3ed268bd516edb30c000701b801bb9f02000601b801a91ff3210cd506001a01b801ed0101000011e302000cdb29f509861ec5c3f09da512a9dbf6c4e308aa9e92fcad068df3fceca102e3b4dbd48f01d59fd0cc896fd9dafd9732e2fae7b91ebbb08aef0a93e5aea509c3c5dde108cf879abf0396c1f4cb02efd7de9501dcce9ef36eef88c364000502ed01ec86ab03000901b801e39be903000601b80193cb56e3ed269ddb16f89d0b000701b801bcf102000601b801c71ff3210cdb06001a01b801e20102000011cf02000ce529ff09861eddc7ccc99b12b891adf8dd08b0e4fdce930692db8fa89f02e5cca9efb101d6c7b2dcb770b1cbaaa9338af3d9871ed3abe8d10a9be3f89b09cb8596df08d5eb8181039981dcf502f1f980ab01ddfbe6cd6fc6a4fd3dc1ecb32387bb956c000801b50104e6fcd704000501b50187fdf556e3ed26bbe5178aa30c000701b501bfcf02000501b5013ff91ff3210ce507001a01b501ce01020000000cf92a9309861f8dcf85a18712d4fc9ce0d108bdf2d2f1df069ca9b4a09b02e9fbc6a5f501d996f6fd9371e1ac84cd33dae5bca31f83a3a4950aabe18c8709da8488db08e3b2ce85039e81adc902f6bbc4d701e0d6f68170f4ddf161000501e10185b4e503001101e10189d2c956e3ed26f7f917aeaf0c000701e101c58b02000601e101dd1ff3210cf906001a01e101a9010100000e240e0a110106130518150203031301100000001106010310202e02141b011503010e28000a01bc010cff2a9909861f9c84bcd58112ddcfbdffe708c1e9f9a2e9069f9abfaacd02eba3a8b6a301d9fbcbba95729689868b33f2e19a851f91d3f6830ab0c6d28109dec3de8d08e7bba593039fc19faf02f7e98cb101e1bf87b771a988c73dc1ecb3229598b310e3b4eb08e4eaf503ffa4fb02b2e2fd018a92af56e3ed2789ff17b9990cb2eb06b2dd03c6dd01dfa574fb40fb1ff3210cff0ad109cf0983038101e701a5694d372321150f0b0705030113119f010101b200350101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1361,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block85 (.nil))
      30 2640 0xf040e0a180e033601180c0d0c0d000a16df010bbf28d909861bced6cfd6c110c8e7969aa70beaeea292e507c480ad80a905c2f7dcde8d02c1aae4aae301c0e6bc99d564fee8d6cb2df3e9e1c51bc5bfbac309979593c108ceceb1cd07e5a5c1d302efc4e5ef02ccb795f101dcc2f0a95d000601be01be9dfd21b4e6ad1290fcc509bfdfdb04e2fcab02cbc8d37a98ef6ec2f122c8bf1ffdd114ded926000701be01929d02000601be01bb1ced230bbf06001a01be01ed01000607c701c928e309861be6daac82b710d79ccdcea10bf594b7b7f307cac797d28f05c7deef9a8b02c3c2b2c68501c28e9eaa8365d6d983dd2e9be2d3931bddbb98a5099f93ddb708d68deacb07ec89a89502f284ce9902ced8b88701de82e28f5c000501c50142f88b9b21d1efeb12a0e09309c881cd04e78ffd02cde9957b83996fa38722e6c91ffdd114f0df27000701c50194fb02000601c501ed1ced230bc906001a01c501cd010103000701c501c702000bcb28e509861bebc1bebeb510da8dd8d8d30bf79c88bfa907cbeef9e2bd05c8d9f2f2f102c3faa8cbbf01c2afe593d965e8a2d9c72ea3e19d891be2a0de9f09a0e09fb508d7cddcb107edb6efef02f2c4c9bb02cf92a5a501dea992bd60000601c50183d4a121d7d89112a3f48909c9d59704e7faa702cea2ef7b98bb6fb6a522eccb1ffdd114f4ad26000701c50195c102000501c50139f71ced230bcb07001a01c501c60100080f9e0114bb02000bcf28e909861bf58fe3b6b110dfefeeedb70bfbabaace9507cebebe839905cacffaa4bd02c4ea94d6b301c2f2f2e785668bb6859b2eb3deb0f51bebebea9309a3f9a3b108dacdbffd07f091ffa302f3c4bfff02d085ffe101def5f39961000601c1019ae6ad21e3a8dd12aa9bf509ccfcab04e9cefb02cf96a37bc2ff6fdce122f8cf1ffdd114fbc926000701c10196cd02000601c1018b1ced230bcf06001a01c101ba0102000014b502000bd128eb09861bf9f6f5f2af10e2e0f9f7e90bfdb2fbd5cb07cfe6a093c705cbcafdfda302c5a28adbed01c394b9d0db669cffdb852ebbdcfaeb1bf0d1b08d09a5c5e5af08dc8db1e307f1bfc6fd02f484bba102d0bfecff01df9ca3c766000601be01a6afb321e9918312adafeb09cecff504eab9a502cfcffd7bd8a16fefff22fed11ffdd114ff9726000701be01979302000601be01951ced230bd106001a01be01b401000507bd010bd528ef09861c83c59aeaab10e8c3908ccd0c81c29de4b707d2b5e4b4a305cdc185aeef02c691f6e6e101c3d7c7a48766c09386d92ecbda8ed71bfa9cbc8109a8dee9ab08df8d95af07f49ad6b102f584b1e502d1b3c7bb01dfe984a35d000601be01bdc1bf21f4e1cf12b3d7d709d1f78904ec8df902d0c3b17c82e57096bb238ad51ffdd11586b326000701be01989f02000601be01a91ced230bd506001a01be01a7010006038001db28f509861c91fad29ea510f196b1abe30c87d990fad907d6ad8ae5ad05d0b290b9a102c7b9d8f78f01c4bc9be18966f4f088972ee3d5ecb91c88cd8def09adc4afa508e3cceae107f8a3adbf02f6c4a3cb02d2e18f9501e0dc95ad5c000501c20143e09cd122869ac112bd93b909d6f1e704eeccf702d1f0bf7cc2cb70d095239cdb1ffdd115919d27000701c20199f102000501c2013ac71ced230bdb07001901c20114950101040007099c010be7298109861caee5c186991182bcf3ea8f0c9486f7a79d07de9bd7c7c105d694a6ce8502ca899d97eb01c685c4db8d67deaa8b932f93cda7fd1ca5aeb1cb09b78fbb9908eccc95c50880b4dbdb02f9c4879702d5bc9ec901e2c2b7c15d000601be01a5d2f522a98ca512d08afd09e0e7a304f3caf302d4cadb7dc29771c3c923c0e71ffdd115a6f126000701be019d9502000601be01831ff3230be706001a01be01f301010000000bf3298d09861ccbd0afee8d1193e3b6a8bb0ca0b4ddd3e107e68aa4a9d505dbf6bce2e902ccd8e1b8c701c7ceedd59168c7e48e8f2fc3c4e3c11cc28fd5a709c0dac78d08f5cbc0a90888c689f702fcc3eae302d897adfd01e4a8d9d563000501c10144eb899922cbfe8912e382c109eadcdf04f8c8ef02d7a4f77ec1e372b6fd23e4f31ffdd115bcc527000701c101a0b902000601c101bf1ff3230bf306001a01c101d10101000013bd02000bfb299509861cdeecf9de85119fa7e2d2830ca8d3a1f1b907eba9aceb8d05dfe2cbc68102ceb8b9ceaf01c8d588fbe9698e8ae5b72fe3bf8b991cd5a5ed8f09c78ccf8508fbcb87c1088dfca8df02fec3d7eb02d9fee2f501e5c29b8d66000601b80199adb122e39fa112efd29909f1ab8704fbf29702d98bdf7f96eb7383f523fcfb1ffdd115cafd26000701b901a2d102000501b9013be71ff3230bfb07001a01b901bc01000507d4010c8729a109861cfbd7e8c5f911b0cea590af07f397f9cda105e5c4e1dae502d187fdef8b01ca9eb1f5ed69f7c4e8b33093b6c6dd1cf28790eb09d0d7daf90984cab2a508968dd6fb0381c3bbb702dcd9f2a901e7a8bda157000501d20145dee3d5238691851382c9dd09fba0c30580f09302dbe5fb018096b76ce39524a1871ffdd115e0d128000701d201a5f502000601d201a31ff3220c8706001a01d2019d01010000690f09081e07060c171819090f010e14000801d0018f02000c8d29a709861d8a8d9ff9f311b9a1c6afc507f78f9ffeab05e8b5ece59702d2afdfffb901cb8386b2ef6aaca1e9f130abb2a4bf1d80b7e2d909d5bda0f309898a87d7089a96ae89038383ad9d02de87ba8301e89bceab5a000601d00181bee72397c9f7138c85bf0a809ba10583af9102dd93890180d69d6d99a724b38d1ffdd115ebbb27000701d001a7c702000601d001c11ff3220c8d06001a01d0018e0102000019020f2718300408040302040c12000704ba01138502000c9129ab09861d93dbc4f1ef11bf83dcc4a907f9dee49f8705eaabf496e302d39fcc8aad01cbc694869b6acfb595c530bbafb8ab1d8a82eecd09d8d6a4ef098c89eba3089cf1bdbd038483a3e102defb94bf01e8e8af875b000601bd0198d0f323a39ac31392adab0a83c2b5058583e502de86bd018180e16dbdb324bf911ffdd115f2d727000701bd01a8d302000601bd01d51ff3220c9106001901bd0113840102000001070081000c9729b109861da290fca5e911c7d6fde3bf07fdd68ad09105ed9cffa19502d4c7ae9adb01ccaae8c39d6b8492978330d3ab968d1d98b3c0bb09ddbbeae90990c9c0d508a0fa94cb0385c395c702e0a8dc9901e9dbc09162000601bc01bbac8523b4d3b5139be98d0a88bd930587c2e302dfb3cb0181c0c76df3c524d1971ffdd115fdc127000701bc01aaa502000501bc013cf31ff3220c9707001a01bc01f50101000012e302000c9f29b909861db5adc695e111d39baa8d870882f59391c905f1898e84ad02d6a786b0c301cdb183e9f56bcab8eeab30f3a5bde51dabc9d8a309e3edf2e10996c987ed08a6b0b3b30387c382cf02e290919101eaf581c90183e8c3db46e9d09d23cbf4cd13a8b8e50a8f8bbb058aec8b02e19ab3018295cf6ebbdd24e99f1ffdd1168bf90cb2eb06b2dd03acbd01dfa574fb3d9b1ff3220c9f0ad109cf0983038101e701a5694d372321150f0b070503011312e2010201bf00390101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1361,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block86 (.nil))
      25 2570 0x1000602df011aa1d5b6e7890fe18087a49f0ba0dbbc87cd0794e8e0b3b105a0aad7e1b503e09ebed7ef24000602bb0102a092a5cea906000602b5010182fcd6f58706000502af013d8fc294bf05001902aa0105049b010a02a50105049b010502a00101bdd988ef050006049b0195e799a30187bfcfbd090005049b015faab2ff569cece153f1889745f4b6bb3f9dd8a53dc1ecb331f7dde12d959abf2bf896c91fe3bbd51dfb85871cdef9cb1bfb82dd1b8cdcd91aaec0df1388bdb3119fafad10e3b4eb0dcf99c90ca8d8d70bfdeef109feac57000501bf0108e4eaf506adbf9105dfe58f0c002901b301430af703001a03cf01ff010406010f190b02040501010910010b0c10054ee580a4b59b0af72891098602b1cdcae6bb01b7aec6bdbd60868cc4e32bd49cfcad1a98f7e49b08ddd2cc890898d2b0f507b4bdacab02ddc690a702bc94b9b901d1dda3b15faab2ff3f9dd8a51fe3bbd5119fafad09849ef304c588c302bbabab749ba7698eb920eff71ffdd113dce108fbcf05e4c302fec5018d0005029c0136d31ced1e0af707001a03ba01bf0103000012070511150a1815110a1610000503ca011001000903ca0116d502000400060284011ab9d99392ff0fefb5bed8990bab81d1acdb079bafcb859705a591ea9db303e3d5f0b9c902b3e59981dd02a299f6d5df30000601d4010183f4c1c9f106000501ce013dc7b899f905001901c901079adbd9fd05000a01c40102b3c99dff05000501bf0101bf86d0c901b8c5c5990196f0a1b50188bbcbeb14000503a9016081cfb956ebdee753f188970c0039019e01300b8103001a039d01d4010bab024fad8bb9b8fd0b81289b098601b8d6a8cdeb60ddfcf1f52bfc95edfb1ab0f3c1fd08e5d195ff08a091e9f307bba192ed02e085f8d102beb5dbcf01d39d95976081cfb93fd7c5c32080c59311af92fb098cc0e504c99c9502bdcbed7585d169eecf218e811ffdd113eee70983e905e4c30381a378000601ff01851ced1d0b8106001901ff010baa01040000430e031d02022b150b010a0000000c030201020b0e18781503151902160101011227000b03d1018f28a909861adbab94b6f11083cd8ca0f70bb9b788e0d507a4c5f9f7d905abef848afd03e8bd82f5c702b6ecd3a7f302a58b81e09101bac198b1c501859ca3da9f61d980cadb3e95ddbb972cb48bf3b51ad2baabd308f0e8e3f108aad186bd07c4e088e302e3c5d7bf02c1cad8a101d5a9e7d973000601d001a8c4ed20a99f9d11c59eb5099889eb04cf84bb02c0dfe3769abf66a0ff21b88f1ffdd1148889098fa705e4c303858d2f000601d001cb1ced270b8f06001a01d0019b0100050dc5010b9328ad09861ae4f9b9aeed1089afa2b5db0bbdc6aaefc107a795be98b505ade58bbcc903e9ece3cfeb02b7dcbfb2e702a5f4bbe38d01bb84a684f10185cc9b95e361fc93f6af2cc48987a11adc85b7c708f481e7ed08add0ea8907c7bb989702e4c5ce8302c2beb2dd01d5f6c8b56f000601fc01bfd6f920b4efe911cbc6a1099bb0ff04d0d98f02c1d39776c58366a0ff21c4931ffdd1148fa50992cb29000501fc019901000601fc01df1ced260b9306001a01fc018b010100000a090f0b251304190a0c0f010503021400050593010e0706151304012f010c0a1d0c0a0e000608a601060a85019528af09861ae9e0cbeaeb108ca0adc08d0bbfcdfbf6f707a8bda0a8e305aee08f95af03eac4d3fcfd02b894b5b8a102a6a998e4cb01bba5eceec70185e496f3c5628dddcc992ccc87d1971ae0eafdc108f5cea9eb08af90dbef07c8e8dff102e585c9a502c2f89ffb01d69cf8e36e000601cd01cb9fff20bad88f11ceda97099d84c904d1c3b902c28cf176daa566a0ff21ca951ffdd11492f309949d05e4c30386df2f000601cd01e91ced260b9506001901cd0116830101000015f502000b9928b309861af3aef0e2e7109282c3d4f10bc3dd9e85e307ab8ce4c9bf05b0d696c6fb03ebf4b4d7a102b984a1c39502a792d2e7c701bbe8fac1f362b0f0f7ed2cdc84e5831aeab689b508f8e7ade708b290bfbb07cbc3efa502e685bfe902c3ebfab701d6e9d9bf73000501ca0140e2b28b20c6a8db11d5828309a0abdd04d3988d02c380a57784e966a0ff21d6991ffdd1149a8f0997c105e4c30387eb30000501ca0137fd1ced250b9907001a01ca01f401020000000b9f28b909861b81e4a896e1109ad5e4f4870bc9f4919c8507af848afac905b3c7a1d1ad03edfc85ded702baac83d3c302a8b0e9ec8101bccdcefef562e5cdf9ab2cf480c2e51af8e6dba308fdccf3e108b6d094ed07cfccc6b302e7c5b1cf02c599c29101d7dceac96f000601df01858d9d20d7e1cd11debde509a5a6bb04d5d78b02c4adb377c4cf66a0ff21e89f1ffdd114a4f9099cb705e4c30389bd2f000601df019b1ced250b9f06001a01df01dd0101000007011f13182d0317030a0207010101011016000803a501c102000ba728c109861b9580f286d910a69a919dcf0bd292d5b9dd07b4a393bc8105b7b3b0b4c503f0dbc7939f02bc8bdbe9ab01bdd3eaa5cd63abf4d0d32d93faeabd1b8bfcf38b0983fefbd908bccfdc8507d582e59b02e9c59ed702c780f78901d8f6ac8166000601c801b3b1b520ef82e511eb8dbd09abf4e304d980b302c6949b7899d76cdc892280a71ffdd114b3b126000701c8018bd501c9fb69e538c31ced240ba70e001a01c801c0010203000703b7010bab28c509861b9ecf96fed510abfca7b2b30bd6a1f7c8c907b6f2d7dcdd05b9a9b7e69103f28ba7edc302bcfbc7f49f01be96f7f8f963cf87fca72da3f7fea91b95c7feff098797ffd508bfcfbfd107d7ddf4cf02eac5959b02c7f4d1c501d9c38cdd63000601dd01cac3c120fad3b111f1b5a909af9bf704dad58702c787cf78c49b6d82c5228cab1ffdd114bacd26000701dd018ce102000601dd01d71ced240bab06001a01dd01b101010000181a1b1302020112021b030c05060e14000703aa0115ab02000bad28c709861ba3b6a9bad310aeedb2bce50bd8a9c8cfff07b89ab9ed8b05baa4bbbef703f2e3989ad502bdb3bdf9d901beb8bee2cf63e0d1d2912dabf6c89f1b9aadc4f90988e4c1d308c18fb1b707d98bbca902eb8590bd02c8aebee301d9e9bd8b67000601de01d68cc72180bbd711f4c99f09b0efc104dbbfb102c7c1a978d9bd6d95e32292ad1ffdd114be9b26000701de018da702000601de01e11ced240bad06001a01de01aa010200001a04011a07141617031038010c12000509010107008104000501c6010bb328cd09861bb1ebe0eecd10b7c0d3dbfb0bdec0bbe6a107bc91e09e9505bd95c6c9a903f4eae9a28b02bedba08a8701bf9d939fd16495aed3cf2dc3f2a6811ba8de96e7098dca87cd08c5cf86e907dd9493b702ecc582a302c9dc86bd01dadcce950183e8c3db41f8e7d92191f4c911fe858109b5ea9f04ddfeaf02c8eeb77999a36dcfbd22a4b31ffdd114c9850cb2eb06b2dd038ef901dfa574fb38ff1ced240bb30ad109cf0983038101e701a5694d372321150f0b07050301131595010101c100290101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1361,2,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 162 0x109502010000108d0800050601f50100051d01ed020a05020410232303033c07060c050feb020300000fe71800050601e50100051c01d5020701041b187f0d042b01110402061000062801c90100050601bb0100050601b30100051c019f021d130c0b2b0b07181f06030403020e050200000f9117000506018b010005060185020100000f830700050601ff0100050601fd020100000ef302010900430101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1361,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block88 (.nil))
      35 246 0x12890221010218301404082107021202010101100512870203000012811d00050601f50100051d01f1021d050120100822072b1903020c0511ef0203000011e51800050601d10100050601ad0100051c01a10210140c020a30080f0136050204080e05020000119b0201000011971d00050601ef0100050601e90100050601e50100055001d5020d010a0521140411050239040404031100075001c3020d02011702082860132e0a060f010e0510c11400051901c1020602021b18120654120a07012f1a0e0510bf0203000010b10201000010a50227210e08022b040112061510040502011005020000109d02013a00430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1361,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block89 (.nil))
      37 214 0x14bd0200050601b70100050601ab0201000014990700051f01f702130c041f0e041404170b0e151b010e0513f51400052d01d50100050601bf0100050601a10201000013910224180f080c090f0606180118020214011005138f02030000138702342804170118181503071102080a01010102120513853900051901f90208151606060e06047632060f03010e0512f70203000012e51a00051e01dd02021206161a0908040213171301040701100502000012c91900050601c10100050601a301000506019902010000128d02010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1361,2,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block90 (.nil))
      33 279 0x189d0200051f01ff02171a0e09240c07121701051003010e0517fb0203000017d70201000017852000053501d9020b341b170114120a0e0403040c0516d702030000169f02050101170110086c1d050b25020d09031005020000168f0201000016870215071404060c1404170738050b010e0502000015f94c00050601e10100052301c5021504130602170f0a11041b1107020a070501120515c11800051f01b50201000015af021701181008300f0504170104090c0e0515ab0203000015990212080210190502140421270210070e0515973300051901f1021604031f140a12062a24070203010e0514ef0203000014d10201000014cb020f03080218071118081612180c0b0101100514c9020337003f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1361,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 205 0x109502010000108d0800050601f50100051f01ed020c0f05042a2d04010f240d0701010e050feb1400053901e90100050601e50100053301d7025101020108250303060805030c050200000fcb02131519070a0e11040318180e0a010e050fc9020300000fbb2e00050601b30100053301a1020b0d041412052f011914030c0605010210050f9f02241106191818070d010303060308010410050400000f912e000506018b010005060187020100000f850700050601ff0100050601fd020100000ef302010900430101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1361,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block92 (.nil))
      35 244 0x1289024511040205021f1414020a0512870203000012811700050601f50100051d01f1020503032a0e08661a11071a170c0511ef0203000011e51800050601d30100050601ad0100051c01a30206050303010a092d20181809020e0e05020000119b0201000011991d00050601ef0100050601e90100050601e70100055201d70202052c041807070306010a040a210d010101121500055001c30205211432010c0d080c0409100c0510c11200051b01c10213061f182b1d0b0503040c0303040301100510bf0203000010b30201000010a702070204021d0b18790a020c0c21050a011005020000109d02013c00430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1361,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block93 (.nil))
      37 242 0x14bf021508031105021810080f092028010e0514bd0203000014b91b00050601ad02010000149b0700051f01f7021606161307081f0206171a020f080e0513f51400052901d50100050601c10100050601a1020100001391023a220a0331050508030101020c05138f020300001389021606082701041411072906060e060e0513853100051901f90212262d021402260c0306020608010e0512f71400053501e70100053501dd020d050215030410330130090408020101100502000012cb02110b151a090c1c0d0b1818010c0512c90203000012c13000050601a301000506019b02010000128d02010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,false⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block94 (.nil))
      33 317 0x189f020100001881021f0b04020a0509180e0a181007011809010f120517fb0203000017d90201000017852b00053901db020207012e0816600f23120602060a0601100516d70203000016a10207040218190216680a04240c1202040310050200001691020100001689020d1c0609090a231b160202070f010e0502000015f95000050601e30201000015c502661204140c0c2d0102181701090105070201120515c11e00051501b702102e032d03070c0528090a0515b51000051901af020201180718083325090b020101010e0515ab02030000159b0212260f05030129060107070a1806100310051599020e171911060513011503050d03020101100515970205000014f102190707410e3a0209040801010c0514ef0203000014d10201000014cb0214222a080b2b12020d0a0a0514c9020378003f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_07Block96 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_07Block68 (.cons rankEight1155Head1231component_07Block55 (.cons rankEight1155Head1231component_07Block42 (.cons (rankEight1155Head1231component_07Block30 hcut04) (.cons rankEight1155Head1231component_07Block23 (.cons rankEight1155Head1231component_07Block26 (.cons rankEight1155Head1231component_07Block29 (.cons rankEight1155Head1231component_07Block82 (.cons rankEight1155Head1231component_07Block78 (.cons rankEight1155Head1231component_07Block74 (.nil)))))))))))
      21 1022 0xe050418010b03122304330a08050e0f000a03aa010601d90119f1dea0ebd50fc49efa8db30b8c968e89c90787dfc391dd18000601c10103d9b284d8c306000601bb01029c84b681f506000601b50101818dd2ddfb06000501af013c9ffbf8d305006501aa01270add03001a03fb01db010bf3024dd59ae2c2ff0add27fd09860596dfd3af9102ad9febdb9f01b4dff3e9f95ed6e7aba72b84c69fa919e990c5ff08cddaecd50889d8c8d107a2ed889902d8c8989b02b6a4adb301cedec1dd5dfcb5933e87a2d71fa9bcb110f6acaf08eee0b104bce48702b5bd9972c79b6794b320a1dd208fd713adeb08e6a505e4c302f7b70184000602d101d11ced1f0add06001a03fb01ed0103000004191503210c023001020c0501020201101600051201100e12021b01210a181d15040c0d000c03d6010602a8011a8585d7999d0fcfe9e7c2ab0b94b9a5afb1078d81c6a9e518000602900103dc938cbabb060006028a01029dd8a189bd0600060284010181edf7e1b306000501fe013cccf3cfcb05001901f901079ee4b18b05000a01f40102b4f6e5d905000501ef0101bba0d4cd01b9add6cf0194c3f6ff0185e0bcb70184b2f4dd5ec2c08b558eeca354a0b38145a89df73eb5c6ef3de4c7c531c1a7d52ccae9bd2c90fc9f1fc0ead91ddab1b31cafcee11c8ae6ab1ae08c8b51003101aa013901001b01aa0117b5010bdb024e8f9185cbd70ae528850986059acdf7ebb902af80c28df701b5e6daeee15f9db5d8bf2ba4d2cb9119fcb1c6d708d490c29d088fdbc0f907a8a3a78102dac995d302b88be2ab01cff8d9e55ec2c08b3eb5c6ef1fc0ead91182fc8708f5aed904c08f9f02b7a481739cd367e1ab20b9e5208fd713bca308eced05e4c302f9cf0185000503850135f91ced1f0ae50ad70900170385010bda010304000f6401e302060d040102180e0909101502011619110108120514e102031a00094d01cf020712042216110118100a070106090e1100055101c102120806181502110807100107110f120c0301121500154b0114e10200050601d50201000014cd0202061602012e610f090c0c010f090d050502120502000014bf020706120a0e481701020a0c010c0514bd020334001001d8010107008114df02000b8f28d909861bd3f795c3a110cbfad9dbc70bed8ec08ac507c5b7e2fb8905c3fe9df3ed03f9da95ae9702c1e7f6a98301c18b93e5b5659284a2eb2dfcc7e1a51bcadea0e30998f4e0a108d0a097ad07c4e088e302f08add8f02c1cad8a101dceceb8964b1bca740a8c4ed21bb948d11c59eb5099889eb04e3f0cb02c0dfe37ab08f6af5a121b88f218e81148889098fa705e4c303858d01c9fb69e537cb1ced240b8f0b8109cf0983038101e701a5694d372321150f0b070503011314de010201c8001d0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_07Block97 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons (rankEight1155Head1231component_07Block96 hcut04) (.cons rankEight1155Head1231component_07Block95 (.cons rankEight1155Head1231component_07Block91 (.cons rankEight1155Head1231component_07Block87 (.nil))))))))
      18 856 0x1899020004000601ff0119d4e38fa7a90fb2eed5fdff0affe1ab90ed06ffecbeadd118000601e70103d5a0b985cf06000601e1010299c6d5b6c906000601db017ffd9b98e705000501d6013bdcc8b69f05001901d101079adbd9fd05000a01cc0102b3c99dff05000501c70101b9add6cf01b8c5c5990192b0cc830184b2f4dd0183e8c3db5d93a4df54a0b38121003901aa012f01001b01aa011898010c8d024cfea9adf5fb0ad727f109860590fa9cd4d502aaceea8f9b01b395d9a2dd5decf1e7c32ad4b3ddcd19cc9f84fb08c48aaca90880d49495079ee4b18b02d5c6dc8702b4f6e5d901ccf79dd15d93a4df3de4c7c51f86b6f510ecf0cd08e9e5d304b7e3a302b4908b71c78766dad9208fd71ffdd113a38108e1af05e4c302f5e50185000601ec01b31ced1f0ad706001901ec010c8c0104000004031814040e0757200202181b160e15000a0686010601d90119e398c6dba30fbbc1f79d950b85f89ea78f0783e3e4dedb18000601c10103d7a88a8d8506000601bb01029ae4ecbb8306000601b5010180c58eb28d06000501af013bfe8f9ff505006501aa01270add03001a038101f9010c87024da9c9d491e90add27f709860593eba7df8702abf6cc9fc901b3faaddfdf5ea1cee9812aecafbbaf19dacfd6e908c8eff2a3088593e9c707a2ed889902d786cded02b6a4adb301cdeaaedb5dc7cfb53e87a2d71f97efe710f6acaf08eee0b104baa2a102b5bd997286ed6794b320a1dd1ffdd113adeb08e6a505e4c302f7b70184000601d701d11ced1f0add06001a038101fc0103000017d3020009000601d90119f6b590cb9b0fc786a3c6dd0b8e96e2c4e7078982eda09318000601c10103da87cbc1cd06000601bb01029cb7e0c0fb06000601b5010181a4fda99506000501af013caaedd7bd05006501aa012701001b01aa0117d2010bf3024de39fb1e1d10ae527ff09860597d7b6c29f02add6a4b5b101b580c986b75ee7f5c0a92b8ca9e38719ede5eed108cfa1fa9b088b93b0df07a8a3a78102d986baf502b88be2ab01cf83f0935e8db2fd3eb5c6ef1faf90ff1182fc8708f5aed904bdcbc902b7a48172dbf567e1ab20b9e51ffdd113bca308eced05e4c302f9cf01c9fb69e535f91ced1f0ae50ad109cf0983038101e701a5694d372321150f0b07050301130be9010401ae001f0101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1231component_07_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1231component_07Block97 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H3_R2_H4_R1_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1319,1,false)] 1321 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1321,1,false)] 1323 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1327,1,false)] 1329 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false)] 1429 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false)] 1309 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1231component_07_closed hcut01 hcut02 hcut03 hcut04)
