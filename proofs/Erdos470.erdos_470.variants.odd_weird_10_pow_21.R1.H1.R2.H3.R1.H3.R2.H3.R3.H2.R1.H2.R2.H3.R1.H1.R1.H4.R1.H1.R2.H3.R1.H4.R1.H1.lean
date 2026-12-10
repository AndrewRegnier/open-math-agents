import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2_H3_R1_H4_R1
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
  private theorem rankEight1155Head1223component_11Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,1,true⟩],1863,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1924 0x5048e01a102000ecb2ba30986098be1d7f0e306d5b6c8fdaf0383f5f2d0a101e8e0ab96c779f5c1a49937b5b4f99721a08695c10b8ad7b1eb0abbe6ddb709e9c5c0e703beccf4bd03a39795cd01bfb39fd172a99d953bf1838b56000501ac01aabb8303000e01ac01bdbd61a1e12befcb1ecf9712e6d70ca8c306a29d02e4a501dae51a000801ac01cb01001a01ac01a0010006048e01cf2ba70986098ea0ead38706d7a0ce9ae30384e0a3c6ad01e9a095aa9b7a96f8f1c537c4ce9cab21a995aacd0b8ddcb8ef0abed693cb09ec9eafbb03bfc7b19903a48a8fe901bfe7de9d72c8ca913c81b98f52000501af01aef8a703000e01af01e69961a1e12bfbcf1ecf9712ebeb0e000b01af01a101000801af01cf01001a01af019b01010000109902000ed12ba90986098fc0b4849906d895d0e9bd038595bc81b301e9c08ab4857aa7d4d89b37cc9aedf521addcf5930b8f9efcb10ac08deed509edcae6e503c084cfc703a4c3ccf701c081fdc372d8a0cf3c89d4915c000501b301b196f903000d01b30194fac761a1e12c81d11ecf9712eeb50f000b01b301bf01000801b301d101001a01b3019801000807ac01109502000ed52bad09860991ffc6e6bd06d9ffd686f10385ffecf7bf01e9fff4c7d97ac98ca5c737dbb4918921b6ec8a9f0b92a483b50ac2fda4e909f0a3d5b903c0ff8ca303a5b6c79301c0b6bc8f72f7cdcb3c9a8a9557000501ac01b5d49d03000e01ac01a3a361a1e12c8dd51ecf9712f3c90e000a01ac01dbfb02000801ac01d501001a01ac019401020000000ed72baf098609939f9097cf06daf4d8d5cb0386b585b2c501ea9fe9d1c37ad9e88c9d37e380e2d321bbb3d4e50b93e6c6f70ac4b4fff309f1d08ce303c1bcaad103a5f084a101c0d0dbb57387a4893ca2a59759000501d601b7f2ef03000d01d60195b7d161a1e12c93d71ecf9712f6930f000a01d601dc9902000801d601d701001a01d60191010100001101030419051b0905150431181200051201050a041d170722070d0c1810080d000d01d401e12bb909860999bcff8da906dfbde5df8d0388beffd9e301ebbfb382d57badb38dcb3888fffac521d299c9c30b9bb398c10acbcbc7a509f8aea1b503c3eec2b703a88fb5e701c1d3f7f373d5d4bf4e000901ce01c38c8903000d01ce01969db761a1e12cb1e11ecf971383850f000a01ce01ddaf02000601ce01200ee103001901ce0110850101000004051d1305012504300612020c00000014010a0308121206104a110706010e25000a06f8010eed2bc5098606e4fbf5b7a9038afe92bc8701ecfef1bdd17c91d9f5cf38b6cbe48121edc788e70ba4c2adcd0ad499e9e10a80b8edb103c6ddf8cb03aae8a4bb01c2f1b3d774b3dbb349000901a901d0c3f503000e01a90197cb61a1e12cd5ed1ecf971392c10e000a01a901dee302000801a901ed01001a01a901f7010100000ff102000ef32bcb098606e7dafda3b7038c9ddbed9901edded0db8f7cc3eda9d138cdb1d8df21fb9de8b90ba989f8930ad8c0faff0a84be93af03c895d3d503ac94dbe501c3c091c974e2deed52000901ad01d79feb03000d01ad0197d4d561a1e12ce7f31ecf97139a9f0f000a01ad01dfbd02000801ad01f301001a01ad01f001020000010700810feb02000ef92bd1098606eaba858fc5038dbda59eab01eebeaff8cd7cf680ddd338e497cdbd2288f4c88b0badd1c2d90adce88c9d0a88c3b9ad03c9cdaedf03adc1938f01c48eefbb7591e2a756000901a901ddfbe108adf3ab07000901a9019891df61a1e12cf9f91ecf9713a1fd0f000a049601e09702000701a9010ef902001a01a901ea01000501a901d702000f8b2be3098606f2d79cd3ef03919c81b1e101f0ddcdd1877e8cbaf9d939a8c9abd722b1f8e7810bbba8a2ab0ae9ddbff70a94d3aba703cdf4bffd03b1c6b98d01c5fb8991769eecd54c000901a301f28fc308b2feeb07000a01a301c8fd61a1e12db08b1ecf9713b9970cb08311000801a301a501000601a3011f0f8b03001a01a301d6010200000fd502000f8d2be509860391d199ece701f0fdc2daf17e9d96e0af39b095fda122b6c0b1c70bbceae5ed0aeb959b810a95ffe2d103ceb1deab03b1fff69b01c695a8b776aec3934c000801ca0110f4ae9508b48dad08000901ca0199ddab61a1e12db68d1ecf9713bbe10cb1d512000701ca01e2c302000601ca011e0f8d03001a01ca01d4010200000d03023016081603181811010302010110000000040e01181305060a08150219100716020101122c000a02bb010f9d2bf5098601f2fceba9c17fa2f595df39ecfb89f122dafd85f70bc8ff81fd0af6d2f3d10aa0e39da103d29bd19b03b5cbdf8b01c7e7a2e777abf7833d0009019a0186a3a508bd81bd07000a019a01809b61a1e12de69d1ecf9713d0b10e0014019a019d01001a019a01c3010005019a010f9f2bf7098601f39ce0b3ab7fb3d0fcb539f4c7dbbb22dfc4d0bd0bcac1c5bf0af88acedb0aa28fd4cb03d2d8efc903b6859c9901c881c28d77bbcdc13ac1a7ad1acc9dc31188c1f708be8fff03e6a8e502a3e5a3019b94c961a1e12dec9f1ecf9713d2fb0ca8c3068feb02e4a501d5e36ffd32f31ec51d0f9f0a9709c70983038101e701a5694d372321150f0b07050301130fc101010197002d0101000100
      (by decide) ⟨931, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block0 (.nil))
      32 2090 0x11d702000dcd2aa509861f8b93b59bad12d3beecdd9b08bd9cc8d8f5069beaa49f8902e9deedc8a701d985dbabb171d8a9dfef33d6d8e5e11f80e8bd870aaaf894ad09e1b0f3c10994d6a39103a0bafbeb0386f28bdb01b2bdebf771caa1e33bbfa3fd63000501b8019cf2c503000e01b801baeb569bd528f4cd18c5fb0b001401b801cd01001a01b801d6010005038901cd02000dd32aab09861f98eedcb7f312dbdc84a1c508c0fba4ecab069ec9ac8b9702eafeb6f9b901d9e5bac8ef728abd93f133edbedabf1f8ebf9cd90aafbfdef309e5d884df0998dbc98f03a1f2d6f503889ec38501b38cc9e971fcaefd3bd9c3a362000501ce01a486db03000d01ce018af7f5569bd52986d318d0e50c0014038601d301001a01d101cc0100050bbe0103012b031268180414141b01010e0e00070bd00111c302000dd92ab109861fa6ca83d4b912e3f99be5ef08c4da80ffe106a1a8b3f7a502ec9e80aacb01dac599e6ad72bcd0c7f33484a4cf9d1f9c95fcab0ab487a9b909e9ff95fd099ce0ef8d03a3aab1ff0389cafaaf01b3dba7db72aebc973bf3e2c963000501b501ab9af103000e01b501b4ff61a1e12998d908001801b501220dd903001a01b501c201000501b501b902000ddf2ab7098612ec96b3aa9908c8b8dd939706a487bbe3b302edbdc9dbdd01dba4f983eb72eee3fbf5349b8ac3fb1fa9ecdbfd0ab8cef3ff09eea6a79b09a0e6958b03a4e28d89038af7b1d901b4aa85cd72e0c9b13c8e81ef5c000501b501b2af8703000d01b5018bf28961a1e129aadf09001a01b501df01001a01b501b801020000119d02000df12ac909861384edf9f79708d3d4f1cdb906aca4d3a7dd02f19ca5ef9301ddc496dca574859e97fb34dfbca2951fd2f0faf30ac6a5d3d109fb9bdaf509acf6878503a9899ea7038efcd7d701b6969fa373f6f0ff5e000901b201c7ebc903000e01b201a9a761a1e129e0f108001a01b201f101001a01b2019c0100050a94010df72acf0986138d8b91bbc108d7b3cde0ef06af83db93eb02f2bbefa0a501dea3f5f9e374b7b1cbfd34f6a296f31fe0c7dac50acaed9e9709ffc2ec9309b0fbad8303aac0f9b10390a98f8101b6e4fd9574a8fe9955000901b201ceffdf03000d01b2018de6b161a1e129f2f709001a01b201f701001a01b201930100050bf2010dfb2ad309861392c9a193dd08d9f2e0c39306b0ede0b19f02f3a6a096b101dee3e08db774d8e999a93585bbba871fe9d6efd10acdf2a59b0a82b2a2a709b3d49bd703abbbb68d03919c899d01b799bbe174cab1d555000901b501d3e2c303000e01b5018f8d61a1e129fefb08001a01b501fb01001a01b5018d01010000118b02000dfd2ad509861395a8a8ffeb08db92a9f4a506b1e2e2fff902f3dbb8d1b701df83d597a174e9c4ffff358d888bd11fee9eba970acfb4e8dd0a83e9fdb109b580d38103abf8d4bb0391d5c6ab01b7b3db8774db8bb35e000901b501d693f503000d01b5018ea3bb61a1e12a84fd09001901b5010dfd02001901b501118a02000501b501f902000e892ae1098613a5e2d888bf08e2cfe29b9106b7a0f2d89502f69acbb3db01e0c393d29d75cdebe88335bad3f58d2089cbf9bb0ad8c3fde90a8cb89fed09bd8b9efd03aee88acf0394aeb4ff01b8d196eb75bfa5e758000901b501e4bca103000d01b5018f9dcf61a1e12aa98909001a01b5018901001a01b501f80102000010eb02000e932aeb098613b3bdffa58508e8edd190eb06bbe9ffe1d702f8a4c5daf901e1e2dd83af76a1b6e9b135e0d38cff20a0b1ee990ae090cfb30a93cee79f09c3e9b3cf03b19aa2b50396cde6c501b9d4b3a97692e6bd5e000901dc01f0b39b03000e01dc0183b561a1e12ac79308001a01dc019301001a01dc01ea010200000512051109147c300302070d0c000000110d0103022907180a0c02032c1801011026000a05fe010e9f2af7098613c3f8aeadd908f0ab89b7d706c1a88fb9f302fae3d8bd9d01e3a29bbeab7785ddd1b5368e9ef6bb20bbdfadbd0ae99fe4bf0a9c9d89db09cbf3ffcb03b489d8c90399a6d59901baf1ef8d76f780f13ac1a7ad59000504c501fedbc703000d01b50190fdc961a1e12aeb9f1ecf9712afc10ca8c3068feb02e4a501d5e31b000801b5019f01001a01b501d90101000010cf02000ea72aff098613cef4cdde9108f5a9aefc9f06c4fc99f4db02fcb8baa9b501e4a1efe5d377c8ccec8d36acd1bce320cdfdd7d50aefa9f2c70aa1fbf68309d1a5dcf303b5fed281039b8cc9d101bbdaeca577b9e7e93add9ce762000501b20188a18f03000d01b20191cf8161a1e12b83a71ecf9712b8a30ca8c30692e102e4a501d6c91b000801b201a701001a01b201ce01020000000eb72b8f098613e4ed8cbf8108ffa5fa85af06cca4aeeaab02ffe1fe81e501e6a198b4a378ceaba1bd36e9b6c9b320f2baac850afbbe8ed70aadb9ced309dc8997c303b9e8c4f1039ed8b2c101bdace6d5718cbca93b9ef4f71acc9dc3119bac9f67000d01de0192f1f161a1e12bb3b71ecf9712ccf30ca8c30699d102e4a501d8b91b000601de01210eb703001a01de01b901010000120c1a0a54110d061818030909040e0000001003030a0405071701140415010131100801122a000701b701010700810000000ec52b9d0986098882fbddad06d2d7c191a10382d6a99f8f01e880cbf98979c3adf097379ecf84b92192afb5ef0b868fe7a50ab7bfcc9909e5c09ae903bd9599b303a1eadea301bee4c1df71fa99db3bd8b2851acc9dc310a3df8d08adf3ab03e6a8e502a3e5a3019480b361a1e12bddc51ecf9712def90ca8c3069fd302e4a501da8b6ffd32f31ec5200ec50a9709c70983038101e701a5694d372321150f0b070503011310a7010101b000370101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,1,true⟩],1637,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block1 (.nil))
      23 1933 0x13052039040302132e0105020c0d000b01cf01e529bd09861d9dba8dacc511c4efd4e7c307fcb2e0ddcd05eca59ca2c102d490f5c9ef01cc8a93aca96af38484f730cbc7d3d91d93de98cf09dbf4ddc50996dff3b908cecfe6890387cad19302efc5a28301dcc394b56ae5e7cb5a000501cf01c0b9e303001101cf01829893569bd526bbe5178aa30c000701cf01a68502000b01cf01e501001901cf01130100050ac3010c050118181e0909062504010f0801011011000a07bb010cf929d109861dcb95908bd911e0a6a3a0cf0888eebec98105f5b7b6b5c502d8a4ea98ab01cec9a68ecd6c9a9a87d33197c683bd1dc1aa828b09eb8e80d909a58d829d08dc8c8fad038caf80df02f484858f01df9c83896c8ce8f73ac1a7ad1ff1dbef63001101b90183e3df569bd526f7f917aeaf0c000701b901ab9902000b01b901f901001a01b901f501000907bb010cff29d709861dd8f0b7a89f11e8c3bae4f9088ccd9adcb705f896bea1d302d9c4b3c9bd01cfa985ac8b6cccadbbd531aeabf89b1dcf80e1dd09efd5cb9f09a9b493bb08e091b5ab038de6dbe902f5b0bcb901e083bdef6cbef6915b000501b80180bfd903001201b801a0e9569bd52789ff17b9990b000701b801acdf02000a01b8010cff02001a01b801e901000507bb01e102000d8329db09861de282d1bba311ee81cabd95088f8cadbedb05fa80c3bf8702daaee4bfc901cfe8efbfdf6cede5898131bdc59baf1dd88ff6e909f2dad2a309aca3c9cf08e2eaa3ff038ee198c502f6a3b6d501e0c8bab36ce0a9cd5e000501b8018aacf503001201b801c9c5569bd527968317c0b50b000701b801ade302000b01b8018301001a01b801e00102000012dd02000d8529dd09861de6cbdec4e511f0e0d2a9a30890abf6efed05faf5c68de102dae3fcfacf01d088e4c9c96cfec0efd731c591ecf91ddcd7c1af09f49d95e509addba4d908e496dba9038f9eb6f302f6dcf3e301e0eaf8d56cf183ab64000501b5018fa302001206830184ddf3569bd5279c8517c4830c000701b501ae01000c0683018501001a01b501dc0100050af7010d9d29f509861e9db8fbb6fd1291d5b0bacb089fa6e7bdc50685f1e5be9902dfe2a2bf9701d387e1bfc16ec78ebfdf32a0a9bff11e93b2bff70a86bbbffd09bef7e9d108f4abf3a10394fda39b02fc8ed18b01e488e3ed6eb9b8935b000501dd01cab2eb03001201dd01d29b569bd527e49d17efab0b000701dd01b4bd02000b01dd019d01001a01dd01ad01010000141305182c04181a08020a010112000504ce010113080113110c60184107010c0d000b04cc01a129f909861ea6cb95ca81129793c092e708a1e5fa9fe90687dbeadbcd02e0ccd3b5a301d3c7cbd3956ee8c68d8b32afc2e3851e9cc1d5830a89c0c78109c1e79fe508f784e1f50395f7dff702fd81cba701e4cde0b16edaebcf5a000501b901d4a08703001101b90186faf7569bd527f0a117f6c70c000701b901b5c102000b01b901a101001a01b901a50101000001070081000da329fb09861eab94a2d3c31299f2c7fef508a385c3d0fb0688d0edaaa702e181ebf0a901d3e7c0dcff6ef9a1f3e132b78fb4cf1ea1899fc90a8b838ac309c39efaef08f8b1999f0396b4fea502fdbb88b501e4f09ed36eebc5ad3ac1a7ad20d996d56d001201b8018fa5569bd527f6a317fa950b000601b80103b68303000b01b801a301001a01b801a101010000128f02000dad2a8509861ec281e4838d12a7cdef9bbb08a9a3b2c6d5068d99fab3e902e38be697c701d5878a8e916fccecf58f32dd8eccc11eb7ef94a70a92cfdc8d09cab5c2a108ff8fadf10398e7968b02ffdab9fb01afc3f6876fbf86833ac1a7ad1acc9dc30ffac4f570000d01db0187f58b569bd52894ad188c9b0c001401db01ad01001901db01128e01020000050e0615030429010133021103010e000000040413024c78560307010a23000b01e101b92a9109861eddb8b2bc9912b8889ea48f08b0e0eaedc10692d88a8c8502e5caf8f9eb01d6c6c8c98d70b193dd93338adab5fd1ed39cd3cb0a9bdef19909d383e4dd098799f9ed039bd6cc9f0382b3a8cf01b0b7b2fb70a3a0b73ae7e6a95e000501e1018584d103000d01e10188ef9f569bd528b8b918a1ef0c001401e101b901001a01e101f9010100001c06241a061302031c13010309050701100000006909010409282b051806060c03160e28000a02f4010dbb2a9309861ee281bfc5db12bae7a6909d08b280b49ed30693cd8cdadf02e68091b4f101d6e6bdd2f770c1efc3e93392a787c71ed7e49e910a9da1b4db09d4bbbfe70988c6b197039c93eacd0382ece5dd01b0d1d2a170b3fa953af0c68b5f000501b80187b68303000e01b80183cd569bd528bebb18a5bd0b001401b801bb01001a01b801f50101000011e502000dc52a9d09861ef8ef80f5a512c8c2cdace308b89ea394ad06989699e4a102e88a8bdc8f01d8868784897195bac59733b8a69fb91eeeca92ef0aa4ee86a509dbd28799098fa4c5e9039ec682b303858c97a301b1d4eedf7187baeb3b9ca4f51acc9dc31093acfd08adf3ab03e6a8e502a3e5a30189e9b3569bd528dcc518b7c30ca8c3068feb02e4a501d5e36ffd32f31ec5210dc50a9709c70983038101e701a5694d372321150f0b070503011311e4010201bb00290101000100
      (by decide) ⟨818, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block2 (.nil))
      32 2685 0x159b02000c8728df09861bc6cea6eda710c3fbe48eb10be7b3ec8aa307c1e6e7d7ff05c1a9a1afbb02c0ccf7f2d501c0ae94deb364e1a9abad2de6b5d9c31bbdb9e8f50994bdf8a708d3a5bae3088fa7bdd302f18cbea102dab7e9f101ddbad8c761000901c401c6fa8303000901c401e5c8a502a3e5a37adba16ce39524a1871ecf9715e0d116000701c401a5f502000601c401a31ec5230c8706001a01c4019a01000801c401158902000c8d28e509861bd4a9ce89ed10cc98fbd2db0beda48f96c107c5c5c3ebb505c488a99bc902c1ecc1a3e701c18df3fbf16593bcdfaf2dfd9bcea11bcb90c8c7099985c2ed08d7cccc810893ace3d102f2c499ab02dbe4a19b01dea8f5cd61000901c401d7d3e103000901c401e7f9d703000501c40198ab6d99a724b38d1ecf9715ebbb0e000701c401a7c702000601c401c11ec5230c8d06001901c40115880200080c880114fd02000c9128e909861bddbbe89cf110d1d78baaf70bf199d19ed507c884d6cdd905c5f2aeb8fd02c2d6f299f301c1cdde8fc565b4f4acdb2e8cb4f1b51bd49fddd3099c8ac9f108dabc8295089685d2a502f3bed68702dcd79bb701def2b3d161000901c001e2e4f503000901c001e9c5a303000501c001c1876dbdb324bf911ecf9715f2d70e000701c001a8d302000601c001d51ec5230c9106001a01c001fc01000504d301eb02000c9728ef09861beb978fb9b710d9f4a2efa10bf789f4aaf307cbe3b2e18f05c8d1b6a58b02c3f6bbcb8501c2adbdad8365e787e0dd2ea39ae6931be1f6bda509a0d294b708dee393b3089a8af8a302f4f6b19102de83d2e101dfe0d0d76000090db301f3bed303000901bd01ebf6d502a3e5a37bfe916df3c524d1971ecf9715fdc116000701bd01aaa502000501bd013cf31ec5230c9707001a01bd01ea01000604d3019f28f709861bfdbbc3dfbf10e4f0c29fd90bfef4f8bb9b07d0e1d8a5d705cca5c0dff302c5cb9db79d01c3ad91d4ab66a9f6fbb52ec1cdacbb1bf494e7bd09a6dca2bf08e4c1ffdb089fbcd5cb02f6ebaac902dfe9c79901e0f3ccdf5c000901d60189e0fb03000901d601ef8ded03000501d601cfc96ebbdd24e99f1ecf97168bf90e000701d601acbd02000601d6019b1ec5230c9f06001a01d601d3010100000f1b062e0e060e1c06020f04031200090dc40114c902000ca328fb09861c86cdddf2c310eaaed1f7f50c82eabac3af07d3a0eb87fb05ce8fc5fda702c6b5ceada901c3ecfbe7ff66cbaec8e12ed0e6cfcf1bfda3fcc909a9e1a9c308e7b1b5ef08a295c49f02f7e5e7a502e0dcc1b501e1bd8ae361000804b7012294f28f04000901c001f0d9b902a3e5a37cf8a56edfe924f5a31ecf9716939516000701c001adc902000601c001af1ec5230ca306001a01c001c80102000014b302000cab298309861c98f29298cb10f5aaf1a8ad0c8ad5bed3d707d89f90ccc305d1e3d0b88f02c88ab099c101c4ecd08fa7678e9de3b92eef9995f71c8fc2a6e109afebb7cb08ed90a29708a7c7a1c702f9dae0dd02e2c2b5ed01e2d086eb6781bda56a000501bd01b080fd03000901bd01f3f0d103000501bd01c9dd6fa881258dab1ecf9716a1cd0e000701bd01afe102000601bd01d71ec5230cab06001a01bd01b201000608e101af298709861ca284acabcf10fae98180c90c8ecb80dbeb07dadea3aee705d3cdd5d5c302c8f4e18fcd01c5acbaa2fb67afd5b0e52efeb2b98b1c98d1bbed09b2f0becf08efffd8ab08aaa0909b02fad59db902e3b5b08901e399c4ef67a2f0e160000501ba01bac0d903000901ba01f5bc9d02a3e5a37df2b96fcc8d2599af1ecf9716a8e916000701ba01b001000607a4013deb1ec5230caf07001a01ba01a701010000148302000cbd299509861cc28487ee9d118e82b7f5ab07e3bba586e505da80e7fcb902cbe98cacf701c78bede7e168a4d7ffbf2fb3caf4911cb8c6c5d709bdc2979d08fa85d5f108b3d793c102fe81f1fb02e6c7dbeb01e59addfd60000901ba01df9fdb03000901ba01fb84e703000501ba0180fb70cab725c3bd1ecf9716c28b0e000701ba01b4d702000601ba01b11ec5220cbd06001901ba01148202000504af01f902000cc1299909861ccb96a281a11193c0c7cdc707e5fab7e98905dbeaed99ed02ccd3bda38301c7cbd7fbb568c68fcceb2fc2e497a51cc1d5dae309c0c79ea108fcf58c8508b6b0829502fefcaed702e7bad68701e5e49c815a000901bb01e9dfb703000901bb01fcd0b303000501bb01a9d770eec325cfc11ecf9716c9a70e000701bb01b5e302000501bb013ec51ec5220cc107001a01bb01f80102000001070081000cc7299f09861cd8f1c99de7119bdddf91f107e9d993fcbf05dec9f585fb02cdf386d49501c8abb798f368f8a380ed2fd9ca8c831ccfacbab509c58ee8e709819c9da308bab5a8930380b489e102e8e78db101e6d2b98761000901ba01f9bf8103000a01ba0181e502000501ba01e6e171a4d525e1c71ecf9716d4910e000801ba01a701000b01ba01c701001a01ba01e9010005069201e502000cc929a109861cddbad6a7a9119ebce6fdff07eaf8ddadd105dfbef7d4d502cea89f8f9b01c8cbaca2dd6988fee7c32fe196ddcd1cd3f484fb09c6d1aca90982d3f8ad08bbe1dfbd0380f1a88f02e9a0cabf01e6f798895a000801ba0120fedeef04000801ba0104ffe7cb02a3e5a37ffb8f71b6db25e7c91ecf9716d7df17000701bb019ee902000b01bb01c901001a01bb01e40102000013db02000ccd29a509861ce6ccf0baad11a3faf6d69b07edb7f08ff505e1a8fcf28902cf92d085a701c98b96b6b169aab6b4ef2ff0b080e11cdd839a8709c9d6b3ad0985c3aec108bebace910381ebe4eb02ea93c4db01e7c0d68d60000901b801899ecb03000901b80181b39703000601b801a3eb71dae725f3cd1ecf9716defb0e000701b8019fed02000b01b801cd01001a01b801da01000504d5010cd329ab09861cf4a897d6f311ac988e9ac507f196cca3ab05e48884de9702d0b299b6b901c9eaf5d3ef69dcc9e8f1308795f5bf1cead9f9d909ce9dfdf30989eabfdf08c2bff48f0383a3bff502ebbffc8501e8aef39357000901e50198fe9503000901e50183e4c903000601e501e0f57290f92685d31ecf9716e9e50e000801e501b301000b01e501d301001a01e501cb01010000060d1806280804070a03320a030405011000000001a80315110205180f0301080e07010e29000a02f7010cd529ad09861cf8f1a4e0b511aef79686d307f2b695d4bd05e4fd87acf102d0e7b1f1bf01ca8aeaddd969eda5cfc7308ee2c7891cefa1c49f09cfe0c1b5098ba29ae908c3ecabb90383e0dea302ebf9b99301e8d3d2957db0c2853ac1a7ad219e9e8363000801bb010584caaf04000501bb0180f5a372a2ff268bd51ecf9716edb30f000701b801a1f502000901b801220cd503001a01b801c70101000013b902000cdb29b309861d86cccbfcfb11b794adcafd07f694f1e7f305e7dc8f98ff02d286fba2d101caeac9fb976a9fb983c930a5c8bbe71cfcf8a3f109d4a88bfb098fc9ac8708c7f1d1b7038598b9ad02eda5f0bd01db96dd8b6a92a6f53ac1a7ad1fa7e8dd0ffac4f508adf3ab03e6a8e502a3e5a30181b2ad569bd5269ddb16f89d0ca8c3068feb03a3bb01d5e36ffd32f31ec5210cdb0a9709c70983038101e701a5694d372321150f0b070503011313b8010201bb003d0101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block3 (.nil))
      24 2341 0xf274403060f03011c0e02050c00000f000803b301cd020003000601ff011a86d081ddd30fd0e39ad1e50b959080deff078db8ddc88b059af6b3c5f703dcb0809fd502af92f4c2d9029de9ccf9b330000601cf010181f5e8e5dd06000501c9013cd0cac0c505001901c4010503b3010a01bf010503b3010501ba0101c4c5eee301afc3f6870195c9af89018cb1f3d97db0c2855f97b59d59abb2ad200039019e012f0bb303001a039701cc010be7024e93f08598f90bb3288b098601b5f1dfc1cf5fa399d3912ba7a2f79f19fdfbadf908d4d3e4d3089781c9bf07d6dda9ef02dd80c39502c7c9e3a501d1b3c1f37db0c28545e6c0d11fdd91df1384d7b909adff9704c494e902c6dcef7484956cf4a522a4b31ecf9714c9856f000701f9018ef902000501f90138ff1ec51d0bb307001a038c01e6010400001f030213051e09090b08041918020a1400090da401179b020004000601e3011aa286d096df0fe19dc9dab90ba0f0c6f7bb0794f695eef705a0b4c39e9303e0a5c2a7e902b1d287a4fd02a096c1b1bf01b7b19dfccb0182fecca2916087c0bb953d90b4d499460019019d01050ed0010a019801050ecb01420193012901001b019301179a010bcf024ee693f0c49d0bbf289709862bd4eee0db1a99a8ed9d08dde2f9df089fcfebfb07dee7f5eb02dfeff9a902caa2d1f901d38ffbff3a000501d201affed51ffec59b1398dcdd09b7ecb304c8f7cd02c9b4eb74fea96de6f922c8bf1ecf9714ded926000701d201929d02000601d201bb1ec51b0bbf06001901d2010bcd0104000016f302000bc928a109861ab8f491c6a90feef8f0f6ff0baad6ac8bed079b9484e4d105a4fdd0a7d503e3c7b9aecf02b3dc81cc9b02a291a2b5c901b8d0e7addd0183f0c9e9e760db8bbcc32bfaedf8cd1ab08ee1fb08e5afcba908a6e6b3ad07e5c68abd02e2a2918f02ccc283bf01d4c7d78979000501d201ed9d83209ab08d13a9b6bb09c087b504ccf4cb02cbd3bd75e48f6ec6bf22e6c91ecf9714f0df26000701d20194fb02000601d201ed1ec5260bc906001a01d201f201000506ea01eb02000bcb28a309861abdbd9ecfeb0ff1d7f8e38d0bacd18d8ff7079cb3ce95e305a5f2d2f6af03e49b84affd02b4919a87a102a2c3b5e9cb01b8f0dcb7c7018487afdec560ebe7a3992c82baca971ab4d6acc108e6f28eeb08a89e8eb707e6f2c1e702e2dfafbd02ccfbc0cd01d4ecb68b7db0c28546f9bcd9209ff8d713ace28109c1d9cf04cddab102cc8ce775f8bd6ed9cd22eccb1ecf9714f4ad019d000701e50195c102000501e50139f71ec5260bcb07001a01e501ea0102000003060402031848041133090d020c540b0d011218000b06f201cf28a709861ac6cfb8e2ef0ff79688bba90bb0c6cf988b079ef2e0f88705a7dcd893e303e5c29ab2d902b4fbcafdad02a3a7dcd1cf01b9b0c6cb9b618d9ef0c52c91d3edab1abde5c1cd08e9f795ef08ab8dc4cb07e9cbb0bb02e3d9ec9902cdeebae901d5b5f48f68000501cd0191fc8520ab89eb13b3b98d09c4fe8304cfa5fd02ccffbb76a1996effe922f8cf1ecf9714fbc926000701cd0196cd02000601cd018b1ec5250bcf06001a01cd010508ab0101070081000bd128a909861acb98c5ecb10ff9f590a7b70bb2c1b09c9507a092aaa99905a8d1dae2bd03e695e5b48702b5b0e3b8b302a3d9f085d101b9d0bbd585619dfad79b2c99a0bef51ac2ad8c9308ebb9d9b108acc59fd507eaf7e7e502e4978ac702cea7f7f701d5dad3916e000501e6019e9bdb20b0d2b513b6e4d309c6d09d04d08be302cdb8e576b5c76f92f722fed11ecf9714ff9726000701e601979302000601e601951ec5250bd106001a01e601d3010100001406031910070f08021503181814040115000a03c20116c502000bd528ad09861ad4aadfffb50fffb39fffd30bb6b6f2a4a907a2d1bd8bbd05aabbdffff103e7bcfbb6e302b69b94aebf02a4be96edd501ba90a5e8d961bfb2a4c72ca8b9e2891acbbca19f08eebee0b508afb4d5e907edd0d6b902e591c7a302cf9af29301d6a491956d000501cc01b6db8720bbe3c913bdbbdf09c9f4d104d1d7af02ceabb976dea36fb993238ad51ecf971586b326000701cc01989f02000601cc01a91ec5250bd506001a01cc01c40102000016af02000bdb28b309861ae286879bfb1087d0b7c3fd0bbca795b0c707a6b0999ef305ad9ae7ebff03e9b7dcbaed02b7badddfd102a5d4d189db01baf085869761f1c5d8c92cbf9fd6e71ad99380f108f386aafb08b3dbe78707f1d5fcb702e6c9a2ad02d0c7a9bd01d792ae9b7db0c28547dbba8920ccbda713c7beb109ceeb9f04d488e102cfd7b7779bad6ff2bd239cdb1ecf9715919d019d000701ed0199f102000501ed013ac71ec5250bdb07001a01ed01ae010200000a27092a020103081c190b010c000000050202010e227214030711071803090d1026000a04dd010be728bf09861afdbcd5d58710988ae6ccd10bc887dbc98307adedd1c5df05b2d8f7c49b03edad9ec38102b9f9f0c1f501bcafc3c19362d5ecc0cd2cecebc0a31af4c0c09508fc95c08708bcaa89c307f9e0c8b302e9b8d8c102d3a0989101d8eee8a77db0c28543eceb9d20edf0e312c0cbe509d8d8bb04d8ebc502d2afb37895c16ac2b523c0e71ecf9715a6f1018e000701bf019d9502000601bf01831ec5240be706001901bf01168301010000000bf328cb09861b98f3a48e9310a8c595d5a50bd3e8a1e1bf07b5ab89eccb05b897879cb703f1a2e0cb9502bcb983a49901bdef81fc8f63ba93a8d12d9ab7a9df1b8fedffb90985a4d59308c4f8abff56000601d401eca88ed504000601d40192c6959948eeb691218fa49f13efc8f90ab4aca714000501d401d587af798fd56baed923e4f31ecf9715bcc512000701d401a0b902000601d401bf1ec5230bf306001a01d401db01010000130508271910080a0c021701020610011016000701c10115c102000bfb28d309861bab97d8b49b10b3c1b585dd0bdbd3a5f1e707baa9afb19305bbeb91d79f02be8de590b101beeed6a3b763fd82c3a92db8e9f0871ba28ca9d1098baee39b08cad798a706edd3cea302ee9d888d02a4c6c4e10193a8d9b1499fb4e921a5c6c713fcf7910abbac8f05a8eca702d6ecd779e18d6bf6f123fcfb1ecf9715cafd0ca8c3068feb03a2d101d5e36ffd3be71ec5220bfb0a9709c70983038101e701a5694d372321150f0b070503011315c0010201ba002b0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block4 (.nil))
      21 2766 0x1916060130130203131d0b020b0d00050782011404031313010c0e0a131d1d070804011011000a03c3010601d8011994acbaefe10f8c9ad6c3870ae49386f98506eea3b2fbc918000601c00103cc86acfdd706000601ba01029483e7e58106000601b4017dbbf4ffaf05000501af013ac6d099a705006501aa012701001b01aa0119bb010ce5024bbd85b0cfa30b8127d90986058488f296ad02a4e190fec301afd3f0cbf55c81a2ccab29e9a6ffe5198bfde6a308aed4cce107f390e4c507b586c2d502d185cc9702bcacebc701ca9cfac17db0c28543b4a8eb1ed1fba512b196e30984f88d04b0a3f302bbc3d57087976996c7218e811ecf9713eee77c0007029b0181a3020006029b01851ec51f0b8106001a03c501dd010300001a060415030e091108130203150201180d01090214000000060f0102180e0f0e0301192106060202102e0007140135021d160213021a290305010c0d000c1ad9010601d80119b4ac96b2af0f9fb48db7e90af1eeae95cb06f780b4d3c718000601c00103d0cfba879906000601ba010296e2efd18f06000601b4017edbbeb0c105000501af013b918c85c905006501aa01270b8f03001a048501f3010cbd024c9d84c3978d0b8f27e70986058abc84bda302a7d5bc9bed01b1b3a490db5cf6a59b852a9ebfbaeb19abf2f08d08b9a6a5af07fd96e28b07bebdc5fb02d4b2a0d902bfbf97a901cc9e93cf5000050498018a86c51ef8f7ab12c8c7cd0990b7c304b5ecbd02bed4fb7195d96a9ca921b88f1ecf9714888926000702db01858d02000602db01cb1ec51f0b8f06001a049801b9010300000f2213020102181305080d2804050201100000001401211d01090f2b05180a0806012700081601091e12240b14051802060b0101040e0f000a0ad9010602b10119bdbeb0c5b30fa4f29d90850af5e3f09ddf06f9bfc7b5eb18000602990103d1f6d089f50600060293010297c796b993060006028d017f898a99fd0500050288013ba6afb6e50500190283010503d6010a01fe010503d6010501f90101c09e8ac305000703d601a5baa90189a7e2f908000503d6018c99bd57b0cacd07000503d601a2c5f1408a83c107000503d601e1e8e32de2cbd307000503d6018488bf1da18bd51d9098ef0b003101bd01370b9303001a03de01df0109040501010a140213060710100302040501010114054cb8bb91d0990b9327eb0986058ca689dad702a8bfed91f901b1f38ea4af5d97dce8b12aadd8ddff19b582859908bcabacb3088086989f07c196b4cf02d5acddb502c0b291c501cce7d1d363000503cb01a2c5f11f8488bf12cf9ed90993dbf704b7b88902bfc7cf71beb56ac2c521c4931ecf97148fa526000802a1019901000602a101df1ec51f0b9306001a03cb01af0100050a81010602a60119c287bdcef50fa7d1a4fc930af7ded1a1e906fadf90e6fd180006028e0103d2ca9b8ba30600060288010297f9a9ed950600060282017f9ff08edb05000501fd013bb1818fb305001901f8010503ce010a01f3010503ce010501ee0101c0c0c8e5050006108b0192bfd9cf0189c0b3ff7db0c2855d9cf39b57c0a18b4fe4d8c944aee5c74095c2f73ac1a7ad30eac8c52deae6d529e5c0d71f89d1891da6abc31d95b5d91bc08ab31acc9dc345003101aa01390b9503001a038a01d5010cab024cc696b8ecdf0b9527ed0986058d9b8ca9b102a8f585ccff01b29383ae995da8b8cf872ab5a5afc919b9c9cfdf08bdedeff50881bdf3a907c2c2ebf902d5e9fbe302c0ebced301cd8cb0d550000501e001aee5c71f89d18912d2ca9f0995ae9104b89def02c080f971d2e36ad5d321ca951ecf971492f326000701e00186df02000601e001e91ec51f0b9506001a038a01aa0103000018c3020009000601e20119cb99d7e1f90fad8fb4d4af0afbd493a9fd06fd9ea3c9a118000601ca0103d3f1b18dff06000601c4010298ddd0d59906000601be017fcdbbf89705000501b9013bc6a4c0cf05001901b401050cbd010a01af01050cbd014201aa01290b9903001a03ac01c2010ca3024ce1cd87a5eb0b9927f10986058f8591c6e502a9dfb6c38b01b2d2edc1ed5dc9f09cb32ac4bed2dd19c2d8e4eb08c0f2f6f90884ada9bd07c59bdacd02d6e4b8bf02c1dec8ef01cdd5eed9500005028201c7a4f31f94e29d12d9a1ab0998d2c504b9e9bb02c0f3cd71fbbf6afbef21d6991ecf97149a8f26000702820187eb02000502820137fd1ec51f0b9907001a03ac01a101040000660d03021813052e01010e07010101180c01010604011600000001041b204027050301010a2a000a0cbf010601d90119d8f4fefebf0fb5accc98d90b81c4b6b69b0780fcffdcd718000601c10103d5ec92928906000601bb010299f48af19f06000601b501018091edd6b106000501af013be699cab905006501aa01270b9f03001a02fe01a5010c97024d8adefcfbbd0b9f27f709860591e499b2f302aafefff49d01b3b2ccdfab5dfc83d0b52adba4c7bb19d0afc4bd08c5bac1bf0888d4badb07c9a180cb02d89c93c902c38b809901cec48bdf7db0c28544ec83f51fa5bbfb12e3a3fd099dc99304bc9aed02c29fcb72b8c96bb59921e89f1ecf9714a4f97b000701d40189bd02000601d4019b1ec51f0b9f06001a02f8019201000502f8010601d90119eb99b3a4c70fc0a8ebc9910b89afbac6c30785fba5a19f0595b8a3eddb03d8babe97c124000601b501029bbcd8c1a706000601af010180ed85a9a906000501a9013c90e0acf105006501a4012701001b01a4011881010c87024dc1cc99edd50ba727ff098602acd3e1e0b501b4b2a186d35ebef2eb8d2af9d78de319e2cdeed508cbc4cfc7088eb3a78307ced2ddf302da918d8102c4f0f4d101cfd787e74b000501d4019d82cd1fbbdea312f0d29509a491fb04bfb28502c484f3738a816c81d12280a71ecf9714b3b126000701d4018bd502000601d401c31ec51e0ba706001901d4010c80010300000007000601d90119f4abcdb7cb0fc5e6fba1ad0b8da4fcced70788bab883c30597a2a98b8f03d9e1d49a9d24000601b501029ca0ffa9ab06000601af0101819ad192e506000501a9013ca683de8d05006501a401270bab03001a03b701ef010bfb024ddd82e8a6e10bab2883098602adbe92d6c101b4f28b9aa75ee0aab8b92b88f0b0f719ebdd83e108cec9d6cb0891a2dd9707d1abccc702db8bc9dd02c5e3eeed01d0a0c5eb4a000503ca01b5c1f91fc6efb712f7a9a109a7b6af04c0fdd102c4f7c773b2dd6ca7ed228cab1ecf9714bacd2600070293018ce1020006029301d71ec51e0bab06001a03ca01f701030000101b0617071204130135070d0c12000903bb0117e7020004000602920119f8f4dac18d0fc8c6838dbb0b8f9fddd2e10789da81b4d5059897abd9e903dab59f9bcb24000601ee01029cd392ddad06000601e8010181b1b787c306000501e2013cb0d5b6db05001901dd0106edd3cea305000a01d80102a4c6c4e105000501d30101c3deb3fd01afc3f6870194fad197018be880c77db0c2855ee5a88358fcaef320003901b7012f01001b01b70117e60109040a0c0125040302010717030503010302010214054deade8fc3a70bad2885098602adf3ab91c701b59280a4915ef1869f8f2b90bd82c119f0a4cea708d08c9a8d0892dab8a107d2d883f102dbc8e88b02c69dabfb01d0c5a4ed7db0c28545c1e1cf1fccb88112fad4e709a988c904c1e3b702c5b0f173c78b6cbafb2292ad1ecf9714be9b0ca8c3068feb038da701d5e36ffd38e11ec51e0bad0a9709c70983038101e701a5694d372321150f0b07050301130bf3010401bb00210101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 290 0x10fb0200050601ed0100051e01dd020a03012e0518150201080f12140704110006019d0110d10200050601bd0100055201ab02100108270910202e020c030201070e0510a9020602020518180b6d11050214130d09070401120504000010a30213021a051602130104090c0101011818040c0108140510a147000527019d01000506019b010005210197020c070d2901141507180a0d0104080c011005109502030000109502010000108902080409032b1a130c220e040904060101103400051601fb02100d1b1c04140f01053d0307040f00074101f30100051f01ed02170811070e0604150112201602010e050feb020300000fd91a00050601d7020100000fc502550c0a080601090f1510070301010e050200000fc302011f00430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block6 (.nil))
      35 286 0x12f902080b0f10353104020d01020301010e0512f71500051701ed02011e101807010f083d0203080c0512eb1200052101e50201000012e102170104272111030418070f0212030301100512df1c00051b01b10210101c30060c06181401070d04010201100512af1600053101a90271061120180f060101012905020d04030104120502000012a502080d050222023c181113030a0c0512a30203000012933200053401fd02052107112c020101170115030d040206101300051601f902060205021123126e060610200d0c0e0502000011e71700050601d90100050601cf0100051d01c5022605052c0808122a15060d090c0511c30203000011bb18000506019f01000506019701000506019102010000118d02010900450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_11Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block7 (.nil))
      36 243 0x15c502072c018703192e010901010a0515c11200051d019f02010000158d020402011748012306150307010c05158b02030000158102150904022f2e020111070b0910050701100514ff3300052301ef0100050601d70100051d01cd0218061e18301401021214010b0c0514c90203000014b71800050601ab0201000014870700050601fd0100052101ed02050303030117010f09090d61132e2001100513eb0203000013e91c00050601df0100050601cf0100052001cb020d1a15031008140301180412020d07020102120502000013bd0201000013a5020925044710051c020e0501030c0513a302033400470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block8 (.nil))
      36 371 0x19c3020a0819010b0d2d020107111602020b08031400077e01f9021505140401011812170617021809030a0201120518f7021f030207010f0118293601020b0a0101102a00052901e50248060f070d0205160119030f04030e0518e1020a0f2e05183014040206050407010e0504000018db2a00050601c90201000018ab02120802060218181517030111210a010407011a000501d00118870200050601f50201000017ed021a05011c102e031f1a0a02081400051901e90100051901d1021c1e18090d01092a0208050501020e0517cf02030000179f021a071b181e040d0117012501070101021005179b2f00052701f70100050601ef0100055101e10209010618110303012f0a290a0a010101100516dd1600051901d9020e1b3711062e02010e03040201010e0516d71400051701c9022130220a0502121e021004030c0516c70203000016b30201000016890203030201080b041c1402541a0404320e0605120502000015df02013a00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1303,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block5 (.nil))
      22 2617 0x1000601d80117ab9ca08abb06000601d2010a809eb2a98706000c01cc0103aadfbbb8ad06000601c6010280868a889b06000601c00174b1a7bdf505000501bb0136a889f29d05006501b6012701001b01b6011f89010fc9024681d4e09fb10a9b26f309860e80aac6b9bd06aed994b1b304d5b8ece8bf028fc8b1bb9101a2f89dd6d755acd8d88926e5e2bfa717a3bb8cb107e193d9bb07a9f7bfc706f0acbcf702b8d2bfed02a5b9befd01bbcb8cdb55a291b53ec3d9c91cb685e71186e9f108b197df0487dca102a4d7f767f8ed61c7fd1edb9b1ecf9712b6dd08b09306929f02e5b101d6b7698d33871cd5210a9b019d001a03ae01c4010300000e040402180e0701020e08027305260602020e020202020318000020000803a4019f020003000601d80117c6d2eec3c706000601d2010a8bfef8c1c306000c01cc0103aed4fdc0c106000601c6010282b2fec0a706000601c00175ba8afaa905000501bb0136e7f485f105006501b601270aa703001a03a4019e010f9d0246d3f8cbcad50aa726ff09860e90e4f5c29106b696ccd89f04daf6fcc0db029287c49db501a4b7dc91d35690ffc08d2793aea8e317bee8cbd507eaa2eec707b2c5e28306f8b788f302bbc1f68102a892add101bda7c6e75c000501ee018d97cd1cd7b9a3119aef9508bb84fb048cbf8502a7aff368f38162bad11effa71ecf9712ccb108b9ff068feb02e8d52f000601ee01c31cd5210aa706001a03a4018f010400001406020c0e15024403011b0a010603031016000703a2011e8d020004000601d80117cb9bfbcd8906000601d2010a8df9d9c5cd06000c01cc0103afa8c8c1ef06000601c6010282e591f4a906000601c00175d0f0ef8705000501bb0136f2c5debf05006501b6012701001b01b6011e8c010f8b0246e1d3f2e79b0aa9278109860e93c3fdae9f06b7b69689b104dbebff8fb50292bcdcd8bb01a4d7d19bbd56a1dba6e3279afafaad17c3b0969b07ebe5b28907b3fdbd8d06f9e3c09d02bbff94af02a8cbeadf01bdcca5e95d000503e80199b7a31cdd81ed119e9adb08bcd795048da4eb02a7e99d6987af62cddf1f85a91ecf9712cfff08bbd1068feb02e99b2f000602a101cd1cd5210aa906001902a1010f86010400001503430201010b1c0c0605010a13000910a9011ddb0200040006029e0117d8f7a2e9cf0600060298010a93e9fcd1eb06000c02920103b1a3a9c5f9060006028c010283fbcc90af0600060286017695a2cda10500050281013792bae8a905001901fc010503cf010a01f7010503cf010501f20101b2e1e19f05000610ab0188859dbd7fd88ecd7db0c28556c992e151a0e6b14fe4d8c93fbe96a53bcba0b53ac1a7ad2dacb4bf28003501c7013301001b01c7011dda010306071f010e0c01020201200302040104031205478ae5e8bced0aaf278709860e9be194f2c906bb94f29ce704decb86fbc30293dca689cd01a5b7b0b8fb56d3eedae527b1e0ef8b17d186f5ed07f0acfccf07b8a4ceab06fde8e69b02bdb6efb902a9f8a28901bebac2ef7db0c2853fbe96a51ceddbcb11a89dad08c1cde3048fd69d02a9959b69c4b96387891f97af1ecf9712dae908c0c7068feb02eaed01d5e3698d33eb1cd5210aaf01ae001901dd010eed02000510a0010601e20118a6d2818bb106000601dc010ab590ee979506000c01d60103bcb0a4dd8706000601d001028ad09684d106000601ca017998e78ddf05000501c50138c7a7cad705001901c001050cdc010a01bb01050cdc014201b601290ad103001a03a801dd010df10248f3f683a2930ad127a909860ecab19aa0b706d0add1e09904ee90b3b5bd029ae4c5f5b301a9d5f6e08558f087ac9b28b2f7d9f5189ec7e993088a97f8b107d0d7dad50794dc92e502c5c7f3c702b1c9b0f701c3ab92915c000501f2018eb0db1dccadb511e181d308ddc39d049d98e302b0e3e56c9ec765cbf71ffdd11ecf971398970ca8c306b2dd02f49301dfa56ffd35951cd5210ad13b001a03a201ee01030000050104220c0218090c191a020901020503031218000909aa011bb5020004000601d80118b4ada8a7f70ed2ceb1e4e10abb8191a3b312000c01c60103beab85e19106000601c001028be6d0a0d706000601ba0179dd98ebf905000501b50138e79cd4c105006501b001270ad703001a038601b4010ddf02499d87f8f7e50ad727af098606d48cadf3cf04f0efbba1cb029c848fa6c501aab5d5fdc359a29ae09d28c9ddced318ac9ec8e5088edfc2f707d4feebf30798e1b8e302c6ffced102b2f5e8a101c499af9756000501d601b38fdd1ddd879311eb84a508e2b9eb049fca9502b28fe36cdbd16685a1208fd71ecf9713a3810ca8c306b6ab02f5e501e0a36ffd35b31cd5200ad73b001a038601da010400001b8f020009000601d80118c288cfc4bd0edaebc9a98b0ac0f1b4afd112000c01c60103c0a5e6e59b06000601c001028cfd8abcdd06000601ba017aa1caca9305000501b501398791deab05006501b0012701001b01b0011b8e010dcd0249c699eecdb70add27b5098606d7eb8a878504f3cec38dd9029da3d8d7d701ab95b59b8159d4ae949f28e0c3c3b118b9f5a8b70893a78dbd07d9a5fd91079ce6dee102c8b7a9db02b4a29fcb01c587cc9d7db0c28541d7eedf1dede0f111f586f708e7b0b904a1fbc702b3bbe16d98db66becb20a1dd1ecf9713adeb0182000701d601f7b702000601d601d11cd5200add06001a038601c7010400001add020009000601d80118d4ad83eac50ee5e7e8d9c30ac8dcb8bff912000c01c60103c2f492ead306000601c001028ec5d88ce506000601ba017afce29d8b05000501b50139b1d8c0e305006501b0012701001b01b0011adc010db90249fd878bbfcf0ae527bd098606dce9afcbcd04f7a2cdc8c1029ef8bac3ef01ac9589c2a95a979daef728fef689d918cc93d2cf0899b19bc507df84e9b907a298bc8902caaca39302b688948301c69ac8a557000503df0188edb71e8483991282b58f08edf9a104a592df02b5a1896dea93678b8320b9e51ecf9713bca3260007029801f9cf02000502980135f91cd5200ae50700190298010dae01040000161b0105210a110601172d0202010e15000903ce0119f3020004000602990118fdbef9c0970efebfafa6c10adaada1e4d312000c02870103c8e4b5f6f106000602810102928986e0f706000601fb017cc9f7b7d905000501f6013a91b7dea105001901f10106edd3cea305000a01ec0102a4c6c4e105000501e70101bcbba2e701afc3f687018fb684950186cef4a57db0c2855ba2b19955d58fe94fe4d8c924003901c7013001001b01c70119f201250407020e0a020b0909030101010110100302030106010118054af8bcecc0c50af727cf098606e885c485ef04ffbfe58ceb02a2d796d7a501aeb4a79ae35badd7cafd29c3a7e7f318f597f1c508a787fb9707ebfa9d9307aea8ae8302ced3b4b102ba8dba8101c8e59fb77db0c28542f78abd1eb690b312a0bd8508fcdd8b04aca6f502b9a5836fa1b168b78120eff71ecf9713dce10ca8c3068feb02fec501d5e36ffd36d31ec5200af70a9709c70983038101e701a5694d372321150f0b07050301130cf9010401cb00230101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1303,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 279 0x10fb0200050601ed0100051c01dd020a0c0811072e0101082803060e0f000601ea0110d10200050601bd0100054e01ab020c08050303230b021819180f09100801100510a902011c1503140e070502181803060209010301120504000010a302080b09431d180b100503050601020e0510a143000521019f01000506019b0100051b019702450201410743050211060a05109502030000109502010000108902781f0e03171918170103050104080301102e00051601fb021828270509010101042f060b04011000064101f30100051f01ed0206071301150713051501010c211d0e050feb020300000fd91a00050601d7020100000fc50202051102014903300902080202020e050200000fc302011f00430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1303,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block11 (.nil))
      35 284 0x12f9022226040c030401181701181305030a0a0101120512f71900051901ed021602183d080327050402080707010e0512eb1400051d01e50201000012e1023308120213050c0c0b0d0e0b0c0512df1800051701b10203030130180d05062404150c0c0512af1200053101a9022b1d10080b0a03180b0c010202040110120005370112a50206080c134c0117010713110203010e0512a30203000012931b00053201fd020a0b1f10082d01011410160201040801101300051401f902782a123c1103040304020f010c0502000011e71500050601db0100050601cf0100051f01c7020f011b1d2705230a0c07030401010e0511c30203000011bd1a000506019f01000506019701000506019102010000118d02010900450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1303,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block12 (.nil))
      36 259 0x15c5020d04011406182807010c171608030401100515c11700051d019f02010000158d021c0e0e1419141d021a0b09030c05158b02030000158102011c0c042b2504160e0305010c0514ff2f00051d01ef0100053601d90212026c0a0a0413040d0903010c0514d71200051901cd02070c1124170114030d1014090f010e0514c90203000014b71a00050601ab0201000014870700050601fd0100052101ed020a0c1a18230307032c04020907050101100513eb0203000013e91c00050601df0100050601d10100051c01cb021a021c0f03310118130502070f010e0502000013bd0201000013a702641008031907050c050112010c0513a302033000470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1303,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block13 (.nil))
      36 411 0x19c30207010617010a1a210201181a0707080110140005019501fb0208100d01082602110b13190213040e0518f70205100b171405180219180220000b2b01e7020e150e0b02151a011804100d09070e0518e10212120a0201182f01101d050701080601100504000018dd022d00052a01340d040201152c010301010101120518db0203000018c90201000018ad0218020a0c02181602150101011305041706090601140502000018873900050601f50201000017ed0206050f10141c17010a280e0204010101100517e91c00051501d30201061117310b2e060a070a0517cf0203000017a102190132030126030601182101060106021005179b2b00051f01f90100057001f1020a0d0115331502160307090818010e0516ef1400051701e10231151b07290c0a07021001010c0516dd1200051901d9021f0e33150312200c0303020101010e0516d71400052101cb024101061804080803010a0e1502011818021003020101160516c70203000016b5020100001689021f0118040f04012f010c0c18030607010701120502000015e102014400450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block10 (.cons rankEight1155Head1223component_11Block9 (.cons rankEight1155Head1223component_11Block14 (.nil))))
      21 2062 0x80c8701deb3e9d3a8974a91a39be2dd0c00060c8d0141dbb8fa95810600060c8d0115f3e8a8dcab0e80aac6b9bd06aed994b1b304d5b8ece8bf028fc8b1bb9101a2f89dd6d7508df9ecd926e5e2bfa715ecc492813300050c8c0107a9f7bfc70500060c8701a5b9befd0400050c870175d798950400560c870193010100001ea90700090c8701e0b999aaf9934ae8b38ea8b10c00060c8d0142a8d69682e50600060c8d01168dc7b280f70e90e4f5c2910c000701d401daf6fcc0db029287c49db501a4b7dc91d350ec8cb39d2793aea8e316869ad3e52000050c8c0107b2c5e2830500060c8701a892add104005f0c8701a80100050ab30197020200080c8401e0e4e1a49bfd4af6f5e1b3ff0c00060c8a0142b5c5dad58b0600060c8a011691ecc8f1d90e93c3fdae9f0c000701d401dbebff8fb50292bcdcd8bb01a4d7d19bbd50fbe4e9d3279afafaad168abeb48b2000050c890107b3fdbd8d0500060c8401a8cbeadf04005f0c84010506ca011de5020300080c8101e1e7b99084bb4ba2bddad6e90c00060c870142dc94a8cbfd0600060c8701169edc8dc3ff0e9be194f2c90c000701d101decb86fbc30293dca689cd01a5b7b0b8fb51aaee8cf527b1e0ef8b1697a9d4fd2000050c860107b8a4ceab0500060c8101a9f8a28904005f0c8101e401000608df01d127a9098601e7cc809dd4c54d99aadf9c9748f3f683a29344b6fcb7c38318a6d2818bb116e7d492c1810ecab19aa0b730000701d101ee90b3b5bd029ae4c5f5b301a9d5f6e08553b5cdaa8b28b2f7d9f516e089ba83088a97f8b107d0d7dad502c5c7f3c702b1c9b0f701c3ab929139000501d1018eb0db1dccadb511e181d308ddc39d049d98e302b0e3e56c9ec765cbf71ffdd11ecf971398970ca8c306b2dd02f49301dfa56ffd35951cd5260ad13b001a01d101e5010100000500080ab901e8ced889bd834dc4f2d8bf810c00060abf0144ddcb85b9f50600060abf0116f4c3d793a70ed2ceb1e4e10c000701d401f0efbba1cb029c848fa6c501aab5d5fdc353e4d6cdad28c9ddced316ecf4daf52000050abe0107d4feebf30500060ab901b2f5e8a10400160ab901e2b9eb0300050ab901b28fe36cdbd16685a10900380ab901bd01000508df019702000add27b5098601e9d1aff5a5c14df0bad1e1eb49c699eecdb7458499d3b0e718c288cfc4bd1781b39be5cd0edaebc9a98b09adfac6fde304f3cec38dd9029da3d8d7d701ab95b59b815493dff0cf28e0c3c3b116f9dffbe70893a78dbd07d9a5fd9102c8b7a9db02b4a29fcb01c587cc9d74000508e501d7eedf1dede0f111f586f708e7b0b904a1fbc702b3bbe16d98db66becb20a1dd1ecf9713adeb0ca8c3068feb02f7b701d5e36ffd35d11cd5260add3b001a08e50196010203000b08eb010a0c0516021907112a061802160d002b08eb011f9302000a9b26f3098601ecf9fecb86e74efdffc3d7cd4acbefb7fbe14681d4e09fb118eecfe7fecb17ab9ca08abb0ef5c9beb2ad06e3febfa2c304fcc394e68f02a1aa958bc101adccbfeda755acd8d88929aacc93f717a3bb8cb108a28f9dcb07e193d9bb02b8d2bfed6b000601d401bbcb8cdb55a291b53ec3d9c91cb685e71186e9f108b197df0487dca102a4d7f767f8ed61c7fd1edb9b1ecf9712b6dd08b09306929f02e5b101d6b7698d33871cd5260a9b44001901d4011f92010200001ea702000aa726ff098601ef90bada9ea34fdae8f3b4e14ba3c498ecc546d3f8cbcad5198bec88a49717c6d2eec3c70f878dd1e2c13b000701d10182af9ba0eb02a3fe9883a501af98c1cee35690ffc08d29db95dbf317bee8cbd508abeadf9707eaa2eec702bbc1f6812f000701d101a7c6e703000501d1018d97cd1cd7b9a3119aef9508bb84fb048cbf8502a7aff368f38162bad11effa71ecf9712ccb108b9ff068feb02e8d52f000601d101c31cd5260aa706001a01d101a601020000000aa92781098601efbeefb28ced4feaa590d9cf4bb292a8ffab46e1d3f2e79b1990dbb8aab917cb9bfbcd890f8a83d4ffef37000701d10183abf1d5a502a4b6edeccb01afbac1f4ad56a1dba6e329e3a1fd9d17c3b0969b08adb9ffb907ebe5b28902bbff94af2f000601d101bdcca5e904000501d10199b7a31cdd81ed119e9adb08bcd795048da4eb02a7e99d6987af62cddf1f85a91ecf9712cfff08bbd1068feb02e99b2f000601d101cd1cd5260aa906001901d1011e9501010000000aaf2787098601f0ca8db9d8cb5098d9e8c8994bddfcd9b7dd478ae5e8bced199fa9c8bd9f17d8f7a2e9cf0f92e5ded7f938000701da0186a1f4f2d302a5e0efa8bd01b0a0c2e58b56d3eedae529fbc6e19b17d186f5ed08b2a7e09f07f0acfccf02bdb6efb92f000601da01bebac2ef7db0c2853fbe96a51ceddbcb11a89dad08c1cde3048fd69d02a9959b69c4b96387891f97af1ecf9712dae908c0c7068feb02eaed01d5e3698d33eb1cd5260aaf44001901da011de3010100001be5020100001bbd02000ad727af098601f7eaab96fc9352ce8eb2a9b14e82979cafd5499d87f8f7e51a80dd89bac718b4ada8a7f70fcd9e9fa39109fca8f0a0f30599dfb58bdb02aecea3e2b501b5c8c8d4d359a29ae09d2b9dbbfbe318ac9ec8e508d2d8e5c7088edfc2f702c6ffced102b7d8839101c499af977db0c28541b38fdd1ddd879311eb84a508f3f1bb049fca9502b6f0b36cdbd167d091208fd71ecf9713a3810ca8c306b6ab02f5e501e0a36ffd35b31cd5260ad70a9709c70983038101e701a5694d372321150f0b07050301131bbc010200001b95020100001ae30201000019f9021208080e0507171237180f0603010e0519f70203028300270101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_11Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,1,true⟩],1825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2318 0x10d502000ea72afd098613cb87a585e308f3c990ebad06c3d7e1d7a102fbeddaf98f01e3f583af8977b18dfa9736a1fadab920c7c9cfef0aed98c5a50a9ff9e29909d1a5dcf303b5a8cbb3039b8cc9d101bbb5fbdf77a2abeb3add9ce75d000501c90184f3fd03000d01c90191b2b3618ed32b83a71ec99512b8a30ca8c30692e102e3df01d6c91b000801c901a701001a01c901d401020000110c19061503302b160601010c1200070f9d0110bf02000eb72b8d098613e0fbbc82b308fdc3e18cdd06cafebed69102ff96cb849f01e5f3f9e8f978b6d28ca736ded3eea920ebff8eff0af9aaafd50aabb59a8909dc8997c303b991de83039ed8b2c101bd87ccef718cbca93b9ef45c000611d90197fbad03000d01af0192d583618ed32bb3b71ec99512ccf30ca8c3069914000502db01d801000711d901210eb703001a01af01be010005089501ad02000ec52b9b098609869f87a9f706d1b0b0859303828aad8dfd01e7d381bbcb79abbddc953793e1efdb218bedf69d0b83f9fcdf0ab5b99afb09e5c09ae903bcbddea903a1eadea301bebf83ed71fa99db3bd8b28556000501ac01a3df8d03000d01ac0193e3a9618ed32bddc51ec99512def90ca8c3069fd315000501ac018b01000801ac01c501001a01ac01ac01000602df01cb2ba109860989fd85b6b906d48ef2f4dd0383a9d7929301e8b2cdf1a579ddc7a2fb37aac3a7952199c1fdf30b88c0d4d10ab9dfbff509e9c5c0e703bdf595a703a39795cd01bf8dd2a372a99d953bf1838b52000501b301aabb8303000e01b301a0a7618ed32befcb1ec99512e6d70e000a01b301dae502000801b301cb01001a01b301a5010100000107008110a102000ecf2ba50986098cbbd9bee506d5f8ca94b9038493f394f701e8f2abbfe179fef8a7bf37b9d9cc9121a2cfadd70b8bc58f9d0abcceadf109ec9eafbb03beefb9fb03a48a8fe901bfc286c772c8ca913c81b98f60000501ac01aef8a703000e01ac01c8fb618ed32bfbcf1ec99512ebeb0e000b01ac01a101000801ac01cf01001a01ac01a001000606e501d12ba70986098ddb83c2fb06d6edb5e4a70384c98196a901e9929aa6ff7a8fd0e9e137c1a4decf21a79685c90b8d87acc30abe85e4ef09edcae6e503bfaccca503a4c3ccf701bfdca0d972d8a0cf3c89d49152000501ac01b196f903000d01ac0194dda5618ed32c81d11ec99512eeb50f000b01ac01bf01000801ac01d101001a01ac019d0100050c9f010ed52bab0986099099d7cba706d8d78d84830385b39d998d01e9d1f7f5bb7ab181eea537d0bb83cb21b0a3b5ad0b908be78f0ac0f4d2eb09f0a3d5b903c0a6f0f903a5b6c79301c090d4fd72f7cdcb3c9a8a9553000501af01b5d49d03000e01af0185f9618ed32c8dd51ec99512f3c90e000a01af01dbfb02000801af01d501001a01af019901010000109702000ed72bad09860991b981cfbd06d9cbf8d3f10385e8ab9abf01e9f1e6dcd97ac1dab0c737d886968921b4ea8d9f0b91ce84b50ac2ac89e909f1d08ce303c0e483a303a5f084a101c0aaef8f7387a48958000901af01b7f2ef03000e01af019aa3618ed32c93d71ec99512f6930e000a01af01dc9902000801af01d701001a01af019601020000108b02000ee12bb709860997d5d3e4ab06de9492e3970387f1f1a1b901eb9190e0ef7b9594fbf137fdfdf2bf21cbcbc4d90b999996f30ac9c19cdf09f8aea1b503c395def503a88fb5e701c1adf1e973d5d4bf58000901af01c38c8903000d01af0195fff5618ed32cb1e11ec9951383850f000a01af01ddaf02000801af01e101001901af01108a010200000ffd02000eed2bc30986099f91cffdaf06e3d198c2ab038ab0c5a9e501ecd0a9cca37bf9a889bd38abc0e1b321e6f3d4850ba2a6c6d70ad28de6d30a80b8edb103c684ccf103aae8a4bb01c2cb8ed574b3dbb359000901a601d0c3f503000d01a60196f9f1618ed32cd5ed1ec9951392c10f000a01a601dee302000601a601200eed03001a01a601fc01000505c6010ef32bc9098606e6afdbb1f5038bcfefadfb01edaff681fd7cabb1d0a338c2a298ed21f4c7dbdb0ba6ed9ec90ad6b48bcd0a84be93af03c7bc83ef03ac94dbe501c399dd8b74e2deed49000901a901d79feb03000e01a901b6ef618ed32ce7f31ec995139a9f0e000a01a901dfbd02000801a901f301001a01a901f501000502f701ef02000ef92bcf098606e98e9ea1bf038cef99b29101ee8fc2b7d77cddbb978938d983d0a722829be3b10babb3f6bb0adadab0c70a88c3b9ad03c8f3baed03adc1938f01c3e8abc17591e2a74c000901ce01ddfbe108aca19107000901ce0197f3ed618ed32cf9f91ec99513a1fd0f000a049701e09702000701ce010ef902001a01ce01ee0102000048030e2605181107080c01040c0000001e1e1006181701020537090201010e24000a058b010f8b2be1098606f1a9e6f09d0390cd97bed301f0aea7d8e57df3d7ebbb399da7f6d522ab97fab30bb987fe910ae7cd9fb50a94d3aba703cd99dfe703b1c6b98d01c5d496e3769eecd549000901a901f28fc308b1abd107000a01a901aae7618ed32db08b1ec99513b9970cb08311000801a901a501000801a9018b01001a01a901db010100000fd902000f8d2be3098606f29ed2c08b039182a5c08501f0ce96c0837e84b0addd39a4f3899322afded2a50bbaca9bb70ae984d6b30a95ffe2d103cdd6f29103b1fff69b01c5eeb0f576aec39352000801a00110f4ae9508b2b9f708000901a00199bf91618ed32db68d1ec99513bbe10cb1d512000701a001e2c302000601a0011f0f8d03001a01a001d801020000000f9d2bf309860394ab95cb9501f2cd8cf9f37f89f4bfed39e1cc9d8322d49491b50bc6dc85e70af4c08ea30aa0e39da103d1c084e103b5cbdf8b01c7c0828577abf78349000901950186a3a508bbaca707000a019501e1e1618ed32de69d1ec99513d0b10e00120195011e0f9d03001a019501c70100050195010f9f2bf5098601f2ecfbe1917f9acd828f39e997afc122d8dae9a70bc89ea38d0af5f7c5a106eca796f903b6859c9901c7da9c9777bbcdc13ab5e7f71ac780d91188c1f708bcbacd03e5c99f02a3abf9019af68b618ed32dec9f1ec99513d2fb0ca8c3068ed102e3df01d5b96fe732e91ebf1c0f9f0a9509c70983038101e701a5694d372321150f0b07050301130fc50101019200390101000100
      (by decide) ⟨912, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block16 (.nil))
      33 2214 0xdad2a8309861ebc82af8f9712a481b5efc108a7d28cecef068c80bccfeb02e2c684a4a501d4dd9c95e36fb6f6affd32d392f2f31eb1f1dec50a90d0ca9709c8c4c89308ff8fadf1039896edb102ffdab9fb01afa1b7e56fa992995c00080bec010ff7b303000e10850187dab1569bd52894ad188c9b0c001401b501ad01001901b501129502000601b501b92a8f09861ed7b3cbeafb12b4b8c78cfd08af8e8985f30691bdc2aeff02e584d8acd101d69cb58197709b89bdc93380d5e1e71ecd99edf10a99ddf9fb09d1919287098799f9ed039b85dbad0382b3a8cf01b094de81708d98f53adc9fab5e000501b50181f1a303000e01b501d4ad569bd528b8b918a1ef0b001401b501b901001a01b501ff0100060bec01bb2a9109861edbfbe5faa112b79789fcc708b0adb38a890692b2adfeed02e5b9e6ae8301d6bca3e8b570abe1ffeb3388a0f4a51ed1e0c5e30a9ba097a109d2c8c9850988c6b197039bc2edd70382ece5dd01b0aef893709defaf3ae4fdb15e000501b80184a29903000d01b80188e8d7569bd528bebb18a5bd0c001401b801bb01001a01b801fb0100050be901eb02000dc52a9b09861ef2e4e8c6df12c4efd8aab908b6ca859ef70696fac88e9302e7c3acb4fd01d7dbcdeccb70ff9ccb9533ae98d0db1ee8c1fd9d0aa2eba9df09d9dddbfb098fa4c5e9039df4c9a903858c97a301b1b1faed70f19fd13b90d3cf62000501d0019096e703000d01d00189cea9569bd528dcc518b7c30c001401d001c501001a01d001ea010200000901230d041418180f080f04040101011016000804c501dd02000dcd2aa309861f8585d183f712cfe9e3e8e108bbc7adafcf069acdf6cdcb02e997e4bac501d8db8989c371c1fed49d33ccc59ad31efadcdce50aa8f49ef709dfbbb7f30994d6a391039fe992d10386f28bdb01b29ae3b571b3f9b93bb3cbe762000501b80199dabf03000e01b8019fd1569bd528f4cd18c5fb0b001401b801cd01001a01b801dc01000501b801d302000dd32aa909861f92de9fb1e912d885acb7bf08bfa5abbc91069dacb9bd9502eab78ebedb01d9bad5bf9d71f4889b8333e3a6d28d1f88b0e4bb0aadbaf6e909e3e1dced0998dbc98f03a1a0c9cf03889ec38501b2e9b1eb71e5fce73bcde5f962000501b801a0eda103000d01b8018adccf569bd52986d318d0e50c001404c501d301001a01bb01d2010005039001c902000dd92aaf09861fa0b6eddfdb12e0a0f5869d08c383a9c8d306a08afcacdf02ebd6b8c2f101da9aa1f4f772a691e1e933fa8889c71f9684ec910ab281cedb09e88881e7099ce0ef8d03a2d880cd0389cafaaf01b3b880a1729880953be8808b62000501d501a8808303000e01d50199cd618ed32998d908001a01d501d901001a01d501c801020000050005010101130627076210030302222007120e00070aa00111bf02000ddf2ab509861fae8fbc8dcd12e8bcbdd4fb08c6e1a7d59506a2e9bf9ca902ecf5e2c78701daf9eeaad172d89ba8cf3490e9c1811fa3d8f3e70ab6c8a6cd09ecaea6e109a0e6958b03a48fb7cb038af7b1d901b486ced772ca83c33c829a9d63000501b501af92e503000d01b5018bd6cb618ed329aadf09001801b501220ddf03001a01b501be0102000011a302000df12ac7098613818f97c19508d1fba1fadb06ab8587eb8702f0d3e0d3c901dd98d3cbdf73eeb7fd8134d58de7af1fccd58ae90ac49caea309f9a195cf09acf6878503a8b5dcc5038efcd7d701b5f2b9f973e08dcd5e000901b201c4cb8b03000e01b2018dc5618ed329e0f108001a01b201f101001a01b201a201020000000df72acd09861389aae08ff308d5d9a0879d06ade3cadad102f1f38ad7df01ddf8a081b974a0c1c3e734ebef9ee91fdaa992bf0ac8e3869509fdc7bac909b0fbad8303a9ed93c30390a98f8101b6c188af749290fb5b000901b201cbdded03000e01b201cac3618ed329f2f708001a01b201f701001a01b2019901000507b2010dfb2ad10986138ee7e5ef8708d897f48fc906afcda1faad02f2dda6dac301deb7fdcff574c1f2c8ab34fb85c3e51fe3b6c2a30acbe7c0e10a80b6a8c509b3d49bd703aae7b89703919c899d01b6f5bcd374b3bdef55000901b501d0bfd903000d01b5018df397618ed329fefb09001a01b501fb01001a01b5019301010000119102000dfd2ad309861391c6a8ded108d9b79e93df06b0c28dca9b02f392b4dbf501ded7ecb79374d2cb8acd3582d0d6a31fe7fd9a950acda9de870a81eddfc309b580d38103aba4cac10391d5c6ab01b78fd6e574c494a95e000901b501d2f0cf03000d01b5018e87c1618ed32a84fd09001901b5010dfd02001901b50111900102000010ff02000e892adf098613a1fdb9fc8d08e0f39aace306b5ff93a9af02f5d188e4a101e09785a2c775b6de989935b093c5972083a5a9c10ad6b78deb0a8abaa9b709bd8b9efd03ae93b8bd0394aeb4ff01b8acf3d175a89b855f000901b601e1969303000e01b60181bd618ed32aa98908001a01b6018901001a01b601fe0102000001070081000e932ae9098613afd688a9ff08e78fecc1d106bac7adb8d502f7daceeb9b01e1b6afa6dd768a98e3c335d68ba1cd209a86e0fb0ade82a0a90a91cfbcad09c3e9b3cf03b0c5948f0396cde6c501b9aff6ab75fbcba73ab5e7f763000501e001ed8ae103000d01e0018fe78f618ed32ac7931ec99512abf30ca8c3068ed115000501e001b901000801e0019301001a01e001ef0101000043021b080e02220c010117012d0102140005140127080c0d0e07032b05170118100206011011000a01b9010e9f2af5098613c08d99c7bb08eecbe8dad506c084b397e902fa99a2f3c701e2f5c8929176eeabf18f3683ce90c120b5aef0a70ae78fd08d0a9a9c86a109cbf3ffcb03b3b4828b0399a6d59901bacd939776dfd2833abcb0df1ac780d910fbb0a508aca19103e5c99f02a3abf90190e18b618ed32aeb9f1ec99512adfb0ca8c3068fa902e3df01d5d16fe732e91ebf210e9f0a9509c70983038101e701a5694d372321150f0b070503011310df010101af00390101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block17 (.nil))
      25 1944 0xd040112060e0a6c500411080c0d000b068b01cd29a309861ce0f8c9b0f711a0c8ac83e107ebf2aba4cf05e0988ed6cb02ced0e3e1c501c8e3d5bac36995ddc39d2fe6fbfbd31cd7b0e3e509c7e5cbf70983dff8f308bebace9103819ffdd102ea93c4db01e793989756000901b80182def103000901b80180b59503000601b8018ad171dae725f3cd1ec99516defb0e000701b8019fed02000b01b801cd01001a01b801e10100050ac3010cd329a909861ceed197dee911a8e3f4d2bf07efd0a9b19105e2f6d1c69502cff08de5db01c9c3a1f09d69c7e78a832ffdddb38d1ce584ebbb09ccaca3e90988869ded08c2bff48f0382d7b4cf02ebbffc8501e8819fc957000901bb0192bbaf03000901bb0182e68b03000601bb01c7cf7290f92685d31ec99516e9e50e000801bb01b301000b01bb01d301001a01bb01d30101000013cf02000cd529ab09861cf399b1ee8f11abc2b7c28907f0efd3b5a705e3ebbd968302d0a59be78d01c9e390d7bb69d8bfcca53085a8c5cb1ce9cbc3ad09cdeec18f0989bdd4eb08c3ecabb9038394c6f902ebf9b99301e8a5f7af7d97f0ff3ab5e7f72197da996c000801bb010583cbdd04000501bb0180dbf972a2ff268bd51ec99516edb30f000701b801a1f502000901b801220cd503001a01b801ce0102000013c102000cdb29b109861d80f2809c8111b3de8090e707f4cdd1c1e905e6ca8085cd02d1c4c5eba301cac2dd8d956a8ac9938b309c89fd851cf79fcb8309d2b59981098de3f9e508c7f1d1b70384cbfdf702eda5f0bd01db96dd8b69fdb9cf64000501dd01a7e8dd03001201dd0198f7569bd5269ddb16f89d0b000701dd01a3bb02000b01dd01db01001a01dd01c001020000081022062301031b110903140c000000140103081c2a0d031a180e0701030e24000a098c010ce529bb09861d97db82e8bf11c1b6cebed907faeaa3d6d705eb929a94f302d3ce8bf29d01cbe28791ab6ade83deb530c281d9bb1d8e8182bd09da80abbf0994f98cdb08cecfe6890386fdd9c902efc5a28301dcc394b56ad0e9f15b000501b801c0b9e303001101b80181fec9569bd526bbe5178aa30c000701b801a68502000b01b801e501001901b80113a9020005098c01fd02000cf929cf09861dc5ad8881bb11dce7eb9abd0887a3c880b305f4a2ceb3bf02d7e198809101cea0db99d76c84f8f589318df192a71dbbc3f1b109e996d0bb09a3a3b2c708dc8c8fad038be190ed02f484858f01df9c83896bf7cab53ab5e7f71ff1dbef66001101ce0183c9ed569bd526f7f917aeaf0c000701ce01ab9902000b01ce01f901001a01ce01fc010200000a141817240d06120f07071201010e14000706870112f102000cff29d509861dd385d6afad11e583b3e99b088b81c68cf505f78191a38902d980c284a701cf80a7cfb16cb782bbef31a4d2c9e11dc997f98709eddda8ad09a7c9d7c108e091b5ab038d98c7eb02f5b0bcb901e083bdef6ca9cde35f000501b50180bfd903001201b50186eb569bd52789ff17b9990b000701b501acdf02000a01b5010cff02001a01b501f001000507be010d8329d909861ddc968acdf911eac0b9c8af088dc09a95a105f8eae8c2e502d9eade878b01cfc0859ded6cd8b3c0b331b3e8eedd1dd2a5a8eb09f0e1e2f909aab8c5bd08e2eaa3ff038e92ecbf02f6a3b6d501e0c8bab36ccafad75b000501b5018aacf503001201b501afbf569bd527968317c0b50b000701b501ade302000b01b5018301001a01b501e701010000000d8529db09861de0dea4dd9f11ed9efcb7f9088edfc499b705f9dfd492d302da9fec88bd01cfdff4858b6ce98c82d531bbb4819b1dd6ec80dd09f2a4809f09abeffcbb08e496dba9038ecffee902f6dcf3e301e0eaf8d56cdbd19161000501b9018fa3c303001101b90184c3e9569bd5279c8517c4830c000701b901aea502000b01b9018501001a01b901e30101000001070081000d9d29f309861e97c0de94e7128e8d9ef2f1089dd7bccbbf0684d9dfd0fb02df9d94999501d2dea5dbf36eb1b29ded3296b9df831e8dbc9fb50a84bedfe709bd8990a308f4abf3a10394addae102fc8ed18b01e488e3ed6ea3dec965000501e301cab2eb03001201e301b7e1569bd527e49d17efab0b000701e301b4bd02000b01e3019d01001a01e301b301010000020206130f201c02081018030d05030110000000650e032a081218020301181501020f0a102a000a02f4010da129f709861ea0d192b3b31293caa4d28508a09690d3eb0686c3b6f0d702e087b09bf901d39e83aaaf6ed2e3a2b132a5d083ff1e96c9cf990a87c39ab309bff7fe9f08f784e1f50395a7ffb502fd81cba701e4cde0b16ec58bbd5b000501b801d4a08703001201b801e0b5569bd527f0a117f6c70b000701b801b5c102000b01b801a101001a01b801ab0101000012a902000da329f909861ea599acc2d91296a8e7c1cf08a1b5bad8810687b8a2c0c502e0bcbe9dab01d3bdf291cd6ee3bbe4d332ad9b96bd1e9b90a78b0a8985b7d909c1afb59d08f8b1999f0395e591df02fdbb88b501e4f09ed36ed5e1f73ab5e7f720d996d50ff7b3cf08aca19103e5c99f02a3abf90186f4df569bd527f6a317fa950ca8c3068ed103b68301d5b96fe732e91ebf210da30a9509c70983038101e701a5694d372321150f0b070503011312a8010201bb002b0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block18 (.nil))
      28 2099 0xc8728dd09861bc199b799c510c0dc87c2c30be58af38af907c0a9ec92cd05c09ed7ebc102c08df9b0ef01c088af9da964cdc3b3f72dddb5f4d91bb886dfcf0992d7cac508d1cbf4b9088fa7bdd302f0c3fc9302dab7e9f101dd8f97a55e000901d301c0ae9903000901d301e4cfdf02a3abf97ac3936ce39524a1871ec99515e0d116000701d301a5f502000601d301a31ebf230c8706001a01d301a301010000171912020a2106151515030a0c12000b03ad018d28e309861bcef285c7b710c8f7d091a10beafa82b0f307c487ea9f8f05c2fd9adb8b02c1ada3b58501c0e7fbd38364ffccfadd2df497ac931bc5dae7a509979ea2b708d5f299b30893ace3d102f1fbb39102dbe4a19b01ddfd9ed75c000901d801d184d303000901d801e780d503000501d80180916d99a724b38d1ec99515ebbb0e000701d801a7c702000601d801c11ebf230c8d06001a01d80191010100004303190120100e0a18110702100513000a0dfd01158502000c9128e709861bd882b9e68310ceb4d5f0b50beeeee1f4ef07c6c6bea7bb05c4e6f1fae702c297bfb7e901c1a7d9a1bf65a0fdffa12e83add18f1bcee89789099aa2dd8308d8e187af089685d2a502f2f5d7e502dcd79bb701dec6cea361000901d501dc93cf03000901d501e8cbf903000501d501a8e56dbdb324bf911ec99515f2d70e000701d501a8d302000601d501d51ebf230c9106001901d501158401020000031602060d043001301105010113000d0696019728ed09861be5db8893f510d6d09ebf930bf4ddf19ae907caa4bcb3fd05c7c5b4eab102c3b6e9bbff01c287a5d79965d387c6872e9a8f88c91bdcbc9edf099ee9b4f508dd87aca9089a8af8a302f4ad8ee302de83d2e101dfb4d5d55c000801bd0121ecea8904000901bd01eafcef02a3abf97be5e36df3c524d1971ec99515fdc116000701bd01aaa502000501bd013cf31ebf230c9707001a01bd01f30100050ca1010c9f28f509861bf7fbf0d18d10e1caa9fdbb0bfcc7b0a2e107cfa1e4c4d505cb98e3a9e902c58ba1c1c701c386e0f4916695e9cf8f2eb8bbd2c11beed6fea709a4f2aa8d08e2e588a1089fbcd5cb02f6a1d88b02dfe9c79901e0c7b4ed5d000901c00183888103000901c001ee93b703000501c001b78b6ebbdd24e99f1ec995168bf90e000701c001acbd02000601c0019b1ebf230c9f06001a01c001db01000504d901d102000ca328f909861c818ca4efd910e787afdccf0c80bc8fe6dd07d1e0b8cd8105cd82bac9c502c5f5bdc4ab01c3c6bec2cd66b79ad3d32ec7d1f7bd1bf7e4ae8b09a7f6e4d908e5d3f69d08a295c49f02f79bfcdf02e0dcc1b501e190e4b960000804d301228e96fd04000901c401efdedb02a3abf97cdfdf6edfe924f5a31ec99516939516000701c401adc902000601c401af1ebf230ca306001a01c401d0010200000107008114bb02000cab298109861c93ad8dacf110f281bb9af70c88a5ceeed507d6dde0ddd905d0d5e988fd02c7c9f5c9f301c4c5f9dfc566f9fcdcdb2ee5fec1b51c89ff8dd309adffd9f108ebb1d29508a7c7a1c702f990c68702e2c2b5ed01e2a3c3d166ed9edf6e000501d501a9d2e703000901d501f2f5a303000501d501b1876fa881258dab1ec99516a1cd0e000701d501afe102000601d501d71ebf230cab06001a01d501ba010200001a181818090c1b121002030603010e14000b069101af298509861c9cbdc1cbbd10f7bec0fa8b0c8c9aaeb2d107d99cb4e68505d2bfc0a8d902c8b491ccd701c585d7ae81679bade19f2ef594e6b11c938cbdb709b18494bd08eea0c09108aaa0909b02fa8aeadb02e3b5b08901e2ecf39d678ecbd360000501ba01b490bb03000901ba01f4c0c702a3abf97dd9db6fcc8d2599af1ec99516a8e916000701ba01b0ed02000501ba013deb1ebf230caf07001a01ba01af01010000148b02000cbd299309861cbcb6f8b6c7118ad495879107e1f7db839f05d8f1b1d7db02cba7f3d6b501c6e4df80d3689099b18d2faaa2e7e31cb2fba4d509bbd3e1c708f8a4c18308b3d793c102fdb6eb8102e6c7dbeb01e4edd9e760000901ba01d8e8a103000901ba01fa888502a3abf97ee88170cab725c3bd1ec99516c28b16000701ba01b4d702000601ba01b11ebf220cbd06001a01ba018a01020000148102000cc1299709861cc5c7acd5931190919ae6a507e4b6af8bcb05dadb88f7b702cc928fd99901c7a4bccf8f68b1cab5d12fb9b98cdf1cbc88d4b909bed89c9308fb93aeff08b6b0829502feb18fd502e7bad68701e5b789b360000901ba01e3a5f503000901ba01fbd3a903000501ba0190d570eec325cfc11ec99516c9a70e000701ba01b5e302000501ba013ec51ebf220cc107001901ba0114800102000013f102000cc7299d09861cd39ffb83851198ace3b58307e894ad988d05ddb9cbe78102cdb1b9ddaf01c8848984e968e3d3fcb72fd09ac4991cc9dcdc8f09c39ef48508ffb9d3f908bab5a89302ffe8c6d302e8e78db101e6a590e561000901dd01f382b303000a01dd01849f02000501dd01cdd371a4d525e1c71ec99516d4910e000801dd01a701000b01dd01c701001a01dd01f0010200003c06140e1030070c08000000031002030612032d12050142030201011022000a01be010cc9299f09861cd7e89592ab119b8ba6a4cd07e9b3d79ca305deaeb7b6ef02cde6c7dee101c8a3f7ec8768f4acbed92fd7e5d6d71ccea3b48109c4e191ab0980f18af708bbe1dfbd0380a5d8fd02e9a0cabf01e6c9e8cb7d97f0ff3ab5e7f720f8a19d0ff7b3cf08aca19104fee9f102a3abf97fe1fd71b6db25e7c91ec99516d7df0ca8c3068ed1039ee901d5b96fe732e91ebf220cc90a9509c70983038101e701a5694d372321150f0b070503011313eb010101b4002f0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block19 (.nil))
      23 2514 0x514fc010601de0119f3e89fe9970fc5bec6a5c10b8d888dd1d30788a888d6ef059794ece1eb03d9d884c5f124000601ba01029c9b9ca9f706000601b401018198819ed906000501ae013ca4e6fda105001901a9010505f2014c01a401280bad03001a02f801f1010bfb024ddbb8dfbbc50bad2883098602adb882f2a501b4eeb4f7e35edeb48dfd2b8880b4f319eb99ecc508ceb3a49708918dca9307d2d883f102db84c3b102c69dabfb01d09ca8b74a000501d401b48dbd1fc69db312f6f88509a988c904c0f1f502c5b0f173b0b16cbafb2292ad1ec99514be9b26000701d4018da702000601d401e11ebf1e0bad06001a02f201f8010300000006000601d9011a81c0ee97890fcdda8ef49f0b92f79cf7cd078c8686e3b10599f3afd1b503dbd2b4a7ef02aed7acf6bb029db1b8fea930000601a9010181dca5c58706000501a3013cc4d5e4bf050065019e01270bb303001a02fa01d7010bf3024e84c2cac59b0bb32889098601b5ce81adbd5f90bdd4e32b9ee1ecad19f8edf49b08d2f9fc890895b3ef8d07d6dda9ef02dcbbfaaf02c7c9e3a501d18aafe97d97f0ff45d8e5a31fd6f3ed1380f8db09adff9704c3a2eb02c6dcef73edaf6cf4a522a4b31ec99514c9856f000701dc018ef902000501dc0138ff1ebf1d0bb307001a02f401eb0103000017a5020009000601de011a9cf28af2ed0fde91a091db0b9ed5bbc3c10793c282fcb5059fb0b5b0c903dfc793ebeb02b19680fee7029fddf2a78d01b78d9a98f10182e4ee91e33c000501a2013d84b3b2fb050019019d01050ef9014c0198012801001b01980117a4010bd5024ed6d6a0d8c70bbf289509865ff4d0e2af2bcca4dba11a949683c708dc87abed089e80b98107dee7f5eb02dfaae8ab02caa2d1f901d2e6becd3f000501d201a294ef1ff8a0e11394fa8709b7ecb304c884d702c9b4eb74e7ab6de6f922c8bf1ec99514ded926000701d201929d02000601d201bb1ebf1c0bbf06001901d2010bd20104000016fd02000bc9289f09861ab3db8dbfab0febe9eebfcd0ba8b9aaadb70799ded591a305a3f8cfbfef03e2e8b8e4bd02b39fc785e102a1d8a2898b01b8acc49d870183d6d5a78560c88badd92bf29cb7d71aaaf7bb8108e3d2beab08a595cbf707e5c68abd02e1dcc3fd02ccc283bf01d49df5cb79000501d201dfa7992094869713a5d0c109c087b504cc80f102cbd3bd75ccfd6ec6bf22e6c91ec99514f0df26000701d20194fb02000601d201ed1ebf260bc906001a01d201fc01000507a001f502000bcb28a109861ab8a3a7ced10feec8b1af970baab3da8fb5079afdff95b905a4edbb8fdd03e3bbf3afe702b3d4d5879302a28aabcff101b8ccb384a50183edb6debf60d8e3effb2bf9e7ca951aafbe92f308e594dbd108a6cd82f507e6f2c1e702e299d6a702ccfbc0cd01d4c2cdb17d97f0ff46ebc4bb2099cdd513a8fbb309c1d9cf04cce6c302cc8ce775e1a76ed9cd22eccb1ec99514f4ad019d000701f90195c102000501f90139f71ebf260bcb07001a01f901f40102000001181d0b0d1002012f010d0c0c0000000c0e16061007011318050636020703011026000b01fd01cf28a509861ac1b3dbed9d0ff485b78eab0baea8b9d3b1079dbcd39de505a6d792afb903e4e2e8c6bb02b4bef189f702a2eebeddbd01b98c90d2e101849af9cdb360fa94f4bf2c88fdef911ab8cbc2d708e899969d08a9bbf0f107e9cbb0bb02e393fafb02cdeebae901d58bfcfd6e000501f70183feff20a4dcd113afd19709c4fe8304ceb1e702ccffbb7689fb6effe922f8cf1ec99514fbc926000701f70196cd02000601f7018b1ebf260bcf06001a01f701e5010100001a040303151b1c110912250901020e000000100101030f09181854230115030810031501122a000a09d6010bd128a709861ac5fbf5fcc30ff6e3f9fdf50bb0a2e9b5af079edbfda1fb05a7cbfdffa703e5b6a391e502b4f3ff8ba902a3a0c8a4a301b9abffb9ff618aedb6e12c90c981cf1abd929ac908e9dbb3c308aaf3a7ef07eaf7e7e502e3d18da502cea7f7f701d5b0d4e369000501de01909ca120aaa48f13b2fc8909c6d09d04cf97b902cdb8e5769ea56f92f722fed11ec99514ff9726000701de01979302000601de01951ebf250bd106001a01de01dd0101000015011d05071f024c080e000907fb0116cf02000bd528ab09861acf8caa9b8f0ffca0ffdd890bb497c8f9ab07a19ad1aaa705a9b5d59f8303e6dd98a8b902b5de9b8e8d02a484dbb1ef01b9ebdd88bb61ac9ebba52c9fdfa6cb1ac69fcaad08ecdfee8f08ade295eb07edd0d6b902e4cbb1f902cf9af29301d5fa84af6d000501cc01a8d6e520b5b38b13b9d1ed09c9f4d104d0e2dd02ceabb976c6f96fb993238ad51ec9951586b326000701cc01989f02000601cc01a91ebf250bd506001a01cc01ce0102000016b902000bdb28b109861adce4f8c9811084bcc8abe70bba86d89fa507a4f8cfb6e905ac94988ecd03e8d7c88ab702b6fdc592a302a59af886a101bacba9be9561dea8828b2cb6c0de851ad3f3d28308f1a6c68108b288bae507f1d5fcb702e682e8f702d0c7a9bd01d6e88be17d97f0ff47cdaecb20c689c513c3d2c309ceeb9f04d393d302cfd7b77783f76ff2bd239cdb1ec99515919d019d000701c30199f102000501c3013ac71ebf250bdb07001a01c301b8010006039f01e728bd09861af89695a4e51094f3d9c9a30bc5e4f6eb9907acb4cbcfed05b1d19dede103eccca7ceb302b9bc999acf01bc8ac2a9c962c2bb8fd72ce483ccf91aef9be1af08fab3f5e508bad584d907f9e0c8b302e8f1d6f302d3a0989101d8c49ac57d97f0ff43eceb9d20e7b6b912c0cbe509d8d8bb04d7f5bf02d2afb377fdf36ac2b523c0e71ec99515a6f1018d000701dc019d9502000601dc01831ebf240be706001901dc01168d01010000191715041913052d0503070903010e15000503880101070081000015e502000bf328c909861b93c7b280c910a5aaeae6df0bd1c395b78d07b3f0c7e8f105b78ea3ccf503f0c18792af02bbfaeda2fb01bdc9db94fd63a6ce9da32d91c6bbed1b8ac3f0db0983c1a5c908c3a1cecd06eca796f902ebe0c4ef02a48d87d30192c6959948e08de32188e3ad13ebd59b0ab2a6c505a7e6c502d587af78f7ef6baed923e4f31ec99515bcc50194000701bd01a0b902000601bd01bf1ebf230bf306001a01bd01e401020000000bfb28d109861ba5e89abde110b0a4f6a5870bd9acd4bf8507b8edeff9c905bae1d28cad02bdcfa5a8c301bec996b1f563e9b0a6ab2daff385e51b9cded0a30989ca9ae108c8ffaac508879cf1d702edd58e9702d7defb9d01dbb388c17d97f0ff3ab5e7f7219f81a50ff7b3cf08aca19104dfedf302a3abf979c9976bf6f123fcfb1ec99515cafd0ca8c3068ed103a2d101d5b96fe73be71ebf230bfb0a9509c70983038101e701a5694d372321150f0b070503011315c9010101c0002b0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block20 (.nil))
      21 2689 0xe05011502054502061219020a0506021000060ae0011e0105112f0815120819160101010e0f000c1ddb010602af0118f8cadecc950efbc6b8e0f30ad8a083fc8912000c029d0103c88ad6d4830600060297010291d39ab2b50600060291017cb1bac5bb050005028c013a8681dc930500190287010503dd010a0282010503dd010501fd0101bcbba2e705000603dd018f99edaf0186cef4a509000503dd0190b9fb55d58fe94fd5828b42e9f7a73ee98bcd3ab5e7f72fddf9e52cefd1b729dda5d51eb093a91cd1fca31cc785a31af697a133003101bd01380af703001a03b901ff010101010402020313115a10120e030e054ae9e09be4bf0af727cd098606e6da99e69d04fec292f5d102a29e88ccdf01ae928594b95b9bde90e729bb93c1e918f0a5a7bf08a5b78d9507eab4fdc907aea8ae8302ce91d4c302ba8dba8101c8bde5f57d97f0ff42e9f7a71eb093a9129cf1ff08fcdd8b04abb9cf02b9a5836f8bc368b78120eff71ec99513dce1018e000601fc0102fec503000501fc0136d31ebf200af707001a03ac01ff0103000019c9020009000601fe01198fb3e198d30f899f878ee50ae283f2e5ff12000c01ec0103cbabfbccd506000601e6010293cdca94b306000601e0017da3a1dadd05000501db013abb8fddc505001901d6010503bd010a01d1010503bd010501cc0101bde7da9105000603bd01909cf0890187ca89c37d97f0ff5be3ea9d56a3c09f15003901b0012f01001b01b00119c8010ce5024bae9ba3c9f90b8127d7098606ecf6ebfb8b05838aad84f702a4a7ced3d901afb1af98cf5bef98dc9129e18b9e9f198786def908ad829fd307f1ca90bf07b586c2d502d0c3b09502bcacebc701c9f59cf3570005028001a789d11ecbf8df12adc8b90984f88d04afb5e902bbc3d56ff1956996c7218e811ec99513eee726000702800181a3020006028001851ebf200b8106001a03aa01e4010400000f0602101c02320111080a10000a03b0010601f10119afad9883dd0f9cb4db9beb0aefdcc193f106f5d29298a518000601d90103cff495dbfb06000601d3010296ac8d83fd06000601cd017ec2cbdef305000501c8013b85bcf98b05001901c301051088010a01be01051088010501b90101bfd98dff05000610880191d4a78704003d01aa012c0b8f03001a039701ff010cc1024c8e87c88b970b8f27e509860589bc9eb3f902a79bb0ddb701b190b6eba15ce484abff2a96999fd119a6f5c69708b7d1ecdd07fbce91b107bebdc5fb02d3efb0bb02bfbf97a901cbf683bd7d97f0ff43fcd6bf1ef2ed9112c4f4d70990b7c304b4fda702bed4fb70ffbb6a9ca921b88f1ec9951488897b000701ed01858d02000601ed01cb1ebf1f0b8f06001a039701bf0103000007060d180402103230020a0801010214000c03ad010601d80119b8bdcca2a90fa1f1e0faff0af3d1a0d7ed06f890e6a0d118000601c00103d19b8af2cf06000601ba01029790a091c906000601b4017ef08ecde705000501af013b9adc939f05006501aa01270b9303001a03ad01eb01000503ad01a9b8e4e6fb0b9327e90986058ba5f5d3d502a885cce09b01b1d094b9dd5d85b5b0c32aa5afc4cd19b082f5fb08bad6a7a907febcffad07c196b4cf02d4e9d58f02c0b291c501ccbfb3894a00050283019591831efdfc8d12cbcabb0993dbf704b6c8cb02bfc7cf71a88f6ac2c521c4931ec995148fa526000802830199010006028301df1ebf1f0b9306001a03ad01b5010300000802180f013302020118170d0102060102011200000014010c062d301403011803090a01012a000c06aa010601d80119bd85e6b1cf0fa4d0a3eac90af5cbd0b9eb06f9b090a4e718000601c00103d1eec5bdf906000601ba010297c2a9d8af06000601b4017f86f085a105000501af013ba5abe0a905006501aa01270b9503001a02fd01e1010cbd024cb791b394ed0b9527eb0986058c9ae1a3c302a8badae1cd01b1f083a0fb5d968df2e52aacfad78b19b4c9cded08bc98c4cf07fff4b6ab07c2c2ebf902d5a6e7b902c0ebced301cce48aef50000501d301a1aea51f83c3cb12cef5ad0995ae9104b7ae9d02c080f971bcb96ad5d321ca951ec9951492f326000701d30186df02000601d301e91ebf1f0b9506001a02fd01b0010300000006000601d80119c6969ad09b0faa8da9c9dd0af9c0affde706fbeee4ad9318000601c00103d395bad4cd06000601ba010298a6bce5fb06000601b4017fb4b2f49505000501af013bbacafabd05006501aa01270b9903001a03ad01cd010cab024cd2c2cff0d10b9927ef0986058e84b8c39f02a9a4f6e4b101b2afe0efb75db7bef7a92abc90fc8719bdd6fdd108bf9cff9b0882e3a4a707c59bdacd02d6a18c8d02c1dec8ef01cdadbabb500005028301b9e8e91f8ed2c712d5cb910998d2c504b8f9c102c0f3cd71e58d6afbef21d6991ec995149a8f26000702830187eb02000502830137fd1ebf1f0b9907001a03ad01a6010300000608040202322707021404180d01040103031200000001021813032d02021305060f04140401102c000a09b8010601d80119d3eee8fe8d0fb2a8f298bb0affafbfa3e106ffcce2b9d518000601c00103d58feab6cb06000601ba010299bcd9baad06000601b4017ff8d79ac305000501af013bdab9e1db05006501aa01270b9f03001a03a701b1010c9f024cfbccbafaa70b9f27f509860590e2fbb2e902aac4a0e8c701b38fada5915de9c8be8f2ad2f2b3c119cbab85a708c3e3d78d088789c9a107c9a180cb02d7d8c38b02c38b809901ce9bc1ed7d97f0ff44dec0cf1f9fa98112dfcbe7099dc99304bbaab702c29fcb72a28b6bb59921e89f1ec99514a4f97b000701fd0189bd02000601fd019b1ebf1f0b9f06001a03a1019801030000188d020009000601ff0119e68fd1bba50fbda2fdd6e30b8798feabd90784ca8acaad0594b6a9f2a103d7ddd4e3f324000601db01029b84ffd5c506000601d5010180d3dcf8ab06000501cf013c84f8968305001901ca0106eca796f905000a01c50102a48d87d305000501c00101c2f6f99701afa1b7e501948ee0df018b9e8db57d97f0ff5ea0d4eb58cdabb920003901a4012f01001b01a401188c020005039301b2aef4b1ef0ba727fd098602ac98d8ee8f01b48ee8c2895eacaac7972af19efdb919ddc5e4ef08c9eccca5088ce7a59907ced2ddf302d9cd8cb302c4f0f4d101cfaea18544000501ef018fb5d71fb5c6f912ecf7af09a491fb04bec0ff02c484f372f3b36c81d12280a71ec99514b3b126000701ef018bd502000601ef01c31ebf1e0ba706001901ef010c86010400001206020e0a18200e02180309080202011017000703800117fb020004000601d90119efa085d9f10fc2e083b5f70b8b8dddefd5078788ded2d90596a08191fd03d984c9fac724000601b501029be992e39106000601af010181819fe79f06000501a9013c9a97b09705006501a4012701001b01a40117fa010c87024dcde0918dd30bab2881098602ad82f4f0f301b4cec690c55ecddbcbdb2b80b5a2b519e6d394d308ccf186f1088fd6939507d1abccc702dac7b18702c5e3eeed01cff7d0d17d97f0ff45a7f09b1fc0d5f512f3cd9309a7b6af04c08ca302c4f7c7739c876ca7ed228cab1ec99514bacd0ca8c3068ed1038ce101d5b96fe738d71ebf1e0bab0a9509c70983038101e701a5694d372321150f0b07050301130bfd010401a800230101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,1,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block21 (.nil))
      19 2644 0x303010301193c68010201080b05301a1301020114150005180108060404161a1a0e130f14040804060202031213000c12eb010602ce0117a6d1ad8cc106000602c80109fea2eee0e506000c02c20103aa8bcfcaf706000702bc01ffd3e2f9e105000602b601749ab8cecf05000502b101369db482c705001902ac01050af3010a02a701050af3010502a20101b088f2cb0500060af30185e4baf37de1e4917d97f0ff5591b18f508485c54fd5828b3eb7b58b3ad8a6993ab5e7f72ccc93d129f5f6db2c00050af301b0bb851ae0f2971ad6d7970b00050af30193c79d0300050af30183bd831080e7c10700050af30194e2b90bb7b7d30bb0dbdd08f5d0dd0f002d01c3014001001b01c3011f9b01420702022d0609060a17050202080e0545f3f487a5c30a9b26f109860dfdcab4d4a706adb98ca6a904d4c3bc9c8d028f93848ce301a2d89c87d5559bf6a8cb26de92efc5179ef1dcc307dfd0c9c107a8bf9ca506f0acbcf702b89589b702a5b9befd01bba69fa15591b18f3eb7b58b1cb0bb851183bd8308b197df0486f69302a4d7f767e4b761c7fd1edb9b1ec99512b6dd08b09306929f02e5b101d6b7698d33871cd5210a9b01aa001a039f01cd01030000090608170f3207030e2f0b010c12000a0ed4010601d80117c282c9e8a506000601d2010a8a818dacd906000c01cc0103ae80af8ef306000601c6010282809ca2c506000601c00175a3819bab05000501bb0136dd91d18305006501b601270aa703001a03a201af01000503a201c687ddb8ef0aa726fd09860e8e81c5f1e306b4f588bfad04da80c1fba10291d1d8958f01a497b4f389568089b697278bd5deb917ba99ebef07e8ddf9a507b18be69906f8b788f302bb83f7b302a892add101bd82ae8556000501ec0180e4d71cd1e7f91197beaf08bb84fb048bd7ff02a7aff368deb362bad11effa71ec99512ccb108b9ff068ed102e8d52f000601ec01c31cd5210aa706001a03a201970100050b9d01080c0d190f1707020144050c0c000903bc011e9f020004000601d80117c6cae3f7cb06000601d2010a8bfbbd8ed706000c01cc0103aed3e9da9d06000601c6010282b2a5e9ab06000601c00175b9e2d2e505000501bb0136e7e19e8d05006501b6012701001b01b6011e9e010f9d0246d3e0abe6e10aa926ff09860e90e088e1ad06b694b2c3c304daf5adcb8f029286e696c101a4b7a3daa75690e1f8b92793a0f0f717bee0c3e107eaa096cb07b2c39d9706f9e3c09d02bbc189dd02a8cbeadf01bda785eb5d000504d0018d81f91cd7afb7119ae9a108bcd795048cbdd102a7e99d68f2dd62cddf1f85a91ec99512cfff08bbd1068ed102e99b2f0006039e01cd1cd5210aa9060019039e010f8f01040000140602041c172403210d1901020404150007160109060503021502010e19361d120301011011000907f9011ded02000aaf2785098617d4a3b2a5bd10000602e6010a91eaccb4d106000c02e00103b0ce99bc9b06000602da010283c8c2bddd06000602d40175fe86f99305000502cf013787d085ab05001902ca0105049d010a02c50105049d010502c00101b2e1e19f050006049d0187eac0a77fd88ecd7d97f0ff56b891d351a0e6b14fd5828b3fb1d9df3bcba0b53ab5e7f72da3c08d2ac884ef29dda5d51ce885f11b95a6bb1b8af7bb1ac780d919c4e9a91984e3b311a4e9f710a094bd0ff7b3cf0caccbd50bcdea870bb0dbdd09878ce908c1cde308aca19105e1cdfd05b5b1bf05a7e6c5048eeec703efa3ad03e5c99f02bc8f9102a9959b02a3abf90190000601c101618ed35dc68d5bdbbf569bd50c000601b5011cdec703001501b2014d01001b01b2011deb0146fcea96f0b70b278509860e98fbd1b08b06b9f2b0d08504ddd3f0bad90293a6909ad701a596f0908156c2ebbf9f27aa82a8b117ccb4cbb707eee6eebd07b6e9c29106fde8e69b02bcf8c0db02a9f8a28901be958d9d7d97f0ff3fb1d9df1ce885f111a4e9f708c1cde3048eeec702a9959b69afdb6387891f97af1ec99512dae908c0c7068ed102eaed01d5b9698d33eb1cd5210aaf0199001901f5010ef60200050d8e010601fa0118a1eeeea9c306000601f4010ab38af8b6af06000c01ee0103bbd8fdbce506000601e801028a9be4f1a306000601e2017980ffa7ed05000501dd0138bc99a3d505001901d80106eca796f905000a01d30102a48d87d305000501ce0101b7ac83e101afa1b7e5018ba7fcd90182faf0b37d97f0ff58d3cfad1c003901b6012e0ad103001a03b401eb010df70248e5cccafcc90ad127a709860ec7c2c298f506cf86fb96fb04ed969688a7029aacfeb2a901a9b4cbeaff58decca5e128aaffe2cf1899e6a1c90888cce0c307cf97e8ef0794dc92e502c587f8a502b1c9b0f701c384e1e35c000501fe0181cba11dc6c58f11ddc38908ddc39d049caeb902b0e3e56c89a565cbf71ffdd11ec9951398970ca8c306b2dd02f49301dfa56fe735951cd5210ad13b001a03ae01f50103000006020213190231011301100c0206060b101600051401370203220e1502130302010f21010e0f000c09bc010601d30118afc7bcd7b50ecfde8ae7d30ab8fa87dca912000c01c10103bdd3ad9ee306000601bb01028bb281c5d506000601b50179c5a3ce9b05006a01b001260ad703001a038601c3010df102498ed6b6869f0ad727ad098606d2e4f9a3bd04eff4d8f7f1029bcca8b6bf01aa9498a0d95990d5ecc728c1e19a8918a7baa99f088d93b8b507d3be8de90798e1b8e302c6bfafa302b2f5e8a101c3f2e99556000501d601a6a3871dd79bc911e7c3df08e2b9eb049edfaf02b28fe36cc6a36685a1208fd71ec99513a38126000701d601f5e502000601d601b31cd5200ad706001a038601e1010300001b9d020009000601d80118bda08b85a70ed7f9d3b6b10abee99782a312000c01c60103bfcddd80e106000601c001028cc89e9a8706000601ba017a89c7f4c905000501b50138fbf6f29105006501b0012701001b01b0011b9c010dd30249b7e0a18ff50add27b3098606d6c2f7afff04f2d39be7bb029cebd2bad501aaf3e4d6b359c2dfb3ad28d8c2d1c318b58eb0f50891da90a707d7e4b2e3079ce6dee102c7f6e6a102b4a29fcb01c4e0f0c757000501ff01cafaed1de7f28311f1c4b508e7b0b904a190a502b3bbe16d83a166becb20a1dd1ec99513adeb26000701ff01f7b702000601ff01d11cd5200add06001a03af01ce010400001305180a0e0c070513021d0a0101050610000000140a080b0401271408031927010a0e28000a038a010601d80118cfc0f3c2bf0ee2f3def4d90ac6d2d68a9b12000c01c60103c29bc7ae8906000601c001028e90c4b59f06000601ba017ae4cdd2b105000501b50139a6b5a6b905006501b0012701001b01b0011ae9010db90249eec2dac7bd0ae527bb098606dbc09fc0d704f6a6caa6f3029ec08ac09d01abf39ff3ab5a85c1bcb528f6ef9bbb18c7a990bd0897e385bf07ddc28edb07a298bc8902c9ebafc902b688948301c5f3cfdf7d97f0ff41fbeff51dfe8ffb11feeffd08edf9a104a4a6ed02b5a1896dd4c9678b8320b9e51ec99513bca30ca8c3068ed102f9cf01d5b96fe735f91cd5200ae50a9509c70983038101e701a5694d372321150f0b07050301130db4010301b4001d0101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 251 0x11810200053901f3020d041b17190a0b0101011811051201040301120510f11800053501e102010501110504181779180a1a010c0e0502000010d71700051f01c1021104030a0707182b05050a0503020e0510bf1400052501af0100050601a70100051f01a302020306100248084b0c013c2711050e0510a10203000010a11a000506019b01000506019902010000108d0700050601ff0100052301f9020410011b100818150318080c03010c0b010112050ff71800053701f10100051801dd0224180b0c3035090901020a050200000fdb020100000fcb0208070c011817180a0e2c110903010e050fc9020300000fc902013400430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_11Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block23 (.nil))
      35 218 0x13810200051d01f302080f28390410011b030b0a010c0512f11200052701eb0100050601e70100053b01b7020d020b12182c01031816140202010101100512b50203000012af0219030f3911010416041305020b0301040103120502000012ab3600050601990201000012830700050601ff0100050601ed0100051d01df0208050408220e11370c0c03160c0511dd1200052901d50100050601cb0100052301c10224011804140f0701190a070705070a010101120511bf0203000011a51e000506019b01000506019502010000119302010900450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block24 (.nil))
      36 266 0x15cf0200050601a702010000159502062704011408110704100418020a0c0110051593020300001589021b1f021701180e07031813090904010201020101140515853b00051b01f70219300e0305020b0c0712020a0a010101100514f51600052101e10100050601d50100053201bf02122017020829300c0c010a0514bd1000051701b3021014160245030807230213020c0514b102030000148f0201000014831e00050601f50100053901ef021102052407050c081701161a020a010c100502000013e5020201180c020a0f040560130332031501100513e30203000013d73400050601d30100050601c30201000013ad020b0248090430160e010407010c05021700470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block25 (.nil))
      36 345 0x19cf02010000198502291f0e0802120611150a18040a060401100519831d00051901f1022a05010f0602160318030b0306020e0518ed0203000018e7020610022d020c0c2227020a0109030e2a00051e01d30201000018b70209051a160211040201072b0a0105060110050200001893021709240818460e02040402010c0518913000051701ff02372c0401010901030c250b010c0517fb1200051b01f702010501161022080d110802180e0f0005019b0117f50203000017dd0800050601ab0201000017810700050601f90100055101eb020302010c091c020c6a120402300c06040201121500051601e302120c052b04130717171a020b0b010e0502000016d3021e042d0415150402010b1e07020c0a01100516d10203000016bd0201000016910201000015e9021b0413041a033001160208290c0515e7020c0c01183f070114031a050702040601100515e502056600450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1301,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 269 0x11810200053301f3021a22042907131f0e030b00066b01f10100053501e302112c0109181701191809030108040e0502000010d71700051f01c1020b054f1d17120b040108050d00056d0110bf0200051f01af0100053601a9020405030d08043018230d100601020e0510a71400051701a3020b0d0b05242639010f0401010c0510a10203000010a118000506019b01000506019902010000108d0700050601ff0100051f01f9021405252a130518230703010101010e050ff71400054301f10100052201dd020c010b010804182d03041414040907050101010114050200000fdb020100000fcb02710201040b09192c1f1401030b010b0210050fc9020300000fc902014000430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1301,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block27 (.nil))
      35 237 0x13810200051b01f502202f010b18071e050b090a0512f11000052701eb0100050601e70100053901b702040a0a2c04042a010115031109100403100512b50203000012af021705183a05020601180a0d0406070207100502000012ab3400050601990201000012830700050601ff0100050601ed0100051f01e102041a1210330518150309050703010e0511dd1400052701d50100050601cb0100052101c30229182a050108100b0c01090205010701100511bf1600052301a501000523019d02030201010c0815070c0b01581b01044001081205119b02030000119702010000119302012600450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1301,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block28 (.nil))
      36 289 0x15cf0200050601a902010000159502061917010414130401130514040216011005159302030000158902190115020e0b48180205020903010201100515853700051901f7021102133e18040f0419020e0503010e0514f51400052301e10100050601d50100053801bf02195a050304120708101601020c0514bd1200051b01b302130302180715081f0301011719031303100514b102030000148f0201000014852200050601f50100054a01f1021d0d1a0c0c1d030814180c0407020e0513ef020627111011140a1903060d0101010e0504000013e70216023023050723090505020e01010101100513e30203000013d74500050601d30100050601c50201000013ad021a35010d0b100304011813070707050201011205021d00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1301,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block29 (.nil))
      36 374 0x19cf02010000198702120c020809060141040230030f16000502850119830200051d01f3020806181502010c64130b020b0d12040b0709120518ed1800055101e9026c050509102e01310a00064e01070100071e01d50201000018b702150b0a040a182e01011804161400097d011893021204090116020b0d0d0b1106010f390110051816000501b6011881026814422f020118020707010205010e0517fb1500051901f70212142109121608181802140101010e0517f50203000017dd1a00050601ab0201000017830700050601fb0100055301eb02090401121125110509101902070d0201101300051a01e3020711031209121f1818020205030405110005670102000016d5020c0902131f4701150302020c01010601100516d10203000016bd020100001693021208044505110303011f0d1408010e0516910203000015e902761417110e141c1a0e02030201010e0515e70209190418180c050718110709010a01020101120515e502056b00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block22 (.cons rankEight1155Head1223component_11Block26 (.nil)))
      21 1603 0x70b8a0101ebc0b4fae1cb4ec091d3cb994a91b9e6e6dd1300060d9c0118db93a2a29f0600060aeb010ee9f1fafaf906ded6dae6b704f8d0d3d3d3029fc7c8f7bd01acc4c5ae8b1e00050b8201298a9cda9b0500050b8701089bd2c59f0500050b8201050b91010501d101420d9b012601001c0be501cb01010000000a9b26f1098601ec9cf9f1b4ff4edefdfb91d54aaecacac48945f3f487a5c318e4ee98ec8317a6d1ad8cc10eefdbdbdab506e1a9d89dbb04fac99ec8e702a0b8c889e901ad88ab9fbf559bf6a8cb299aaeef8f179ef1dcc3089eefe38307dfd0c9c102b89589b76d000601d401bba69fa15591b18f3eb7b58b1cb0bb851183bd8308b197df0486f69302a4d7f767e4b761c7fd1edb9b1ec99512b6dd08b09306929f02e5b101d6b7698d33871cd5260a9b44001a0a9401a5010100001eb902000aa726fd098601eeb2c8d5af9b4fbbc2f1e5894b85fcf5dc8d46c687ddb8ef1981fefcc9af17c282c9e8a50f8198fdf8e93a000701d10180b2ffa8a302a38bc5c0ed01aed3dcf3db568089b69729cae5adeb17ba99ebef08a8c7bcaf07e8ddf9a502bb83f7b32f000701d10182ae8503000501d10180e4d71cd1e7f91197beaf08bb84fb048bd7ff02a7aff368deb362bad11effa71ec99512ccb108b9ff068ed102e8d52f000601d101c31cd5260aa706001a01d101b801000603a501a926ff098601eee0eb90d8f54fcaf985c8a74b94c5a7cae346d3e0abe6e11986ecb7eea117c6cae3f7cb0f848deea8c730000701d40181afa4e2ed02a3c4858a8301aef5cfecb55690e1f8b929d2eeb8a517bee0c3e108aa968ba107eaa096cb02bbc189dd2f000601d401bda785eb04000501d4018d81f91cd7afb7119ae9a108bcd795048cbdd102a7e99d68f2dd62cddf1f85a91ec99512cfff08bbd1068ed102e99b2f000601d401cd1cd5260aa906001901d4011ea7010100001df502000aaf2785098601efebd2c2d6834ff99bc0f2814bc09ebd96e546fcea96f0b71995b4e9dcf717d4a3b2a5bd0f8cecbfb7e13b000701d10184a49592cb02a4edc3e5c501afdba8d6c356c2ebbf9f29eb89d7d317ccb4cbb708af81f7f707eee6eebd02bcf8c0db2f000601d101be958d9d7d97f0ff3fb1d9df1ce885f111a4e9f708c1cde3048eeec702a9959b69afdb6387891f97af1ec99512dae908c0c7068ed102eaed01d5b9698d33eb1cd5260aaf44001901d1011df401020000000ad127a7098601f5fe9cb39afd51ffb49188ff4db7ed8cf09b48e5cccafcc919e7f9d9d08918a1eeeea9c30fbeafb5e39f09f8b3dfbaeb0594e591f6b502acadfcc1bb01b49bcadabd58decca5e12af4a489ad1899e6a1c908cabab5890888cce0c302c587f8a502b6ddd2b901c384e1e37d97f0ff4181cba11dc6c58f11ddc38908f0b1f3049caeb902b5f6ab6c89a567a7b91ffdd11ec9951398970ca8c306b2dd02f49301dfa56fe735951cd5260ad101b8001903ca011bf3010100001bcb0206070727010178181404120402190e051bc9021201341a12030201080e100a020a0c0110051bc7020500001ba3020100001af10203010102181106010212026d250f010a0c0b12050200001a87020602021503110b200903321501010e051a8302120402111c02310a0c021114010b0e051a8102057e001f01010803e7010602b101179dc0f8edf506000602ab0109faae8f9ce906000c02a50103a8e4dab4a3060007029f01feefcfec9505000602990173ecf5dfdb050005029401368894e8b3050019028f0106eca796f905000a028a0102a48d87d305000502850101afc3f68701afa1b7e50185b086cf7db0c2857d97f0ff54f0849b4fe4d8c94fd5828b3e9efac73ac1a7ad3ab5e7f72cbad7c529e5c0d729dda5d51ca5ac891ad6b4c31acc9dc31ac780d91989da811984e3b310fce79f0ffac4f50ff7b3cf5f002d01b6013c01001b01b6011fc1010fe10245d8c2eac9df0a9726ed09860df88daef59306aafab89dfd04d2d9e4fcb1028ea8e889ff01a298beb99954fac5a48726cefccac91795e4acdf07dccc8ef507a5d0aea906edd3cea302b79ae4e302a4c6c4e101badcefd554f0849b3e9efac71ca5ac8910fce79f08adf3ab0485aaef02a3e5a367bbe361a1e11ecf971ec99512afc108acef068feb02e4a501d5e3698d32f31cd5210a970a9509c70983038101e701a5694d372321150f0b07050301130fe0010301ba00070101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_11Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,1,true⟩],1847,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2217 0xeb72b89098613d9989b899708f9ffaf9bb906c8b2deaddd02fdffe5899301e599bcd2a578879fe1fb36c98eb89520df88d4f30af582f1d10aa7acb0f509dc8997c303b7e490a7039ed8b2c101bcbd99a377f8b2ff3b9ef4f75a000511fc019199c903000d01b201929ba760e8b72bb3b71ebd9112ccf30ca8c30699d102e2d301d8b91b000801b201b701001a01b201c901000601b201c52b97098613eca6a9c6e50982d79ec38b06cee28decf70380f2b4ebd901e6f7ecc0cf78fbddb49136fe87c69f20feeaf6f90affcea7d30ab1acb8bf09e5c09ae903bb8ee89503a1eadea301bdf4888971fa99db3bd8b28558000501ac01a3df8d03000e01ac01a99560e8b72bddc51ebd9112def90e000b01ac018b01000601ac01210ec503001a01ac01b7010005129a010ecb2b9d09860986b3e0c1e506d1bfc6e3b9038291a095f701e7d793a6e179add3a0bf3794e08391218cb9ced70b84939a9d0ab5d184f109e9c5c0e703bcc5d6fb03a39795cd01bec2b7c772a99d953bf18352000602e201aabb8303000d01af0193e5fb60e8b72befcb1ebd9112e6d70f000a01af01dae502000801af01cb01001a01af01af0101000010ab02000ecf2ba109860988f1b796a106d3a8c287e50382fb92b28b01e896d7eaed79cef793b337a3f0abdd2195c3b3eb0b8796bbf90ab8bee2bd09ec9eafbb03bdbfcbbf03a48a8fe901bef6d79b72c8ca913c81b98f5c000501b301aef8a703000e01b3018ebf60e8b72bfbcf1ebd9112ebeb0e000b01b301a101000801b301cf01001a01b301aa01000904cc01a902000ed12ba30986098a90a2c0bf06d49cffd9fb0383b08bc09501e8b6ba8cf379dfc98ced37abb8c083219a88a6b50b88d88ce70ab9f5d1a309edcae6e503bdfcc5e103a4c3ccf701bf90e78572d8a0cf52000901d601b196f903000e01d601a2e160e8b72c81d11ebd9112eeb50e000b01d601bf01000801d601d101001a01d601a801020000070607021b180f0311080518181105031000000013061917310108010e250c010c26000a0cc2010ed52ba70986098ccdf994fb06d685fafea7038499fddca901e8f5fed0ff7a80ecffe137bac8e8cf21a3928bc90b8bdbaec30abce3aeef09f0a3d5b903bef6baa503a5b6c79301bfc586d972f7cdcb4f000901c301b5d49d03000e01c301cba560e8b72c8dd51ebd9112f3c90e000a01c301dbfb02000801c301d501001a01c301a3010100001306080e15161c1b1e0d05010c1200070b800110a102000ed72ba90986098dece4bf9906d6fab8d0bd0384cef6eab301e995e0f3857a91bef99b37c290fcf521a7d6fe930b8d9cffb10abe9a9dd509f1d08ce303bfb3b4c703a5f084a101bfdf96c37387a48953000901b301b7f2ef03000d01b30194dfc760e8b72c93d71ebd9112f6930f000a01b301dc9902000801b301d701001a01b301a00102000001070081109502000ee12bb30986099486fd92af06dbc0ecebab0386d7d4b0e501eab4cc9da37ae4d8d8bd37e7f9e2b321beafbb850b94e593d70ac5acc7d309f8aea1b503c1e497f103a88fb5e701c0e1e5d573d5d4bf5c000901af01c38c8903000d01af0195c4f160e8b72cb1e11ebd911383850f000a01af01ddaf02000801af01e101001a01af019401020000108702000eed2bbf0986099bc0818fe306e0fbded8af038995ab85a101ebf399e9c77bc8c4b1993895aadc9721d9cceac10b9deef8eb0acdf5e0b70a80b8edb103c4d1f5bd03aae8a4bb01c1fec4d174b3dbb358000901a601d0c3f503000e01a601bebd60e8b72cd5ed1ebd911392c10e000a01a601dee302000601a601200eed03001901a601108602000505a1010ef32bc5098606e3d997cef1038ab496afbf01ecd2c0cfd97bfaba9dc738ac83998921e79bc29f0ba2b3ebb50ad29aace90a84be93af03c688e4a303ac94dbe501c2ccf48f74e2deed49000901a901d79feb03000d01a90196fba360e8b72ce7f31ebd91139a9f0f000a01a901dfbd02000801a901f301001a01a901ff010100000ff902000ef92bcb098606e6b6d0c5b3038bd381d9dd01edb1e7b5eb7cacb089f538c2dbd5fb21f4ea99fd0ba6f8ddff0ad6bef99b0a88c3b9ad03c7bfd38903adc1938f01c39ba3cd7591e2a752000901a901ddfbe108a8fcdd07000901a90197b88960e8b72cf9f91ebd9113a1fd0ca8c312000701a901e09702000701a9010ef902001a01a901f801000501a901e502000f8b2bdd098606eecefba8f9038fafc3d8b701efcfdbe8a17dc291ceff3986e58cd1229dd6a1970bb4c7b5dd0ae3acdeb10a94d3aba703cbe49fbb03b1c6b98d01c586b287769eecd54c000901a901f28fc308ae859d07000901a90198eebb60e8b72db08b1ebd9113b9970cb08312000801a901a501000801a9018b01001a01a901e4010200000fe302000f8d2bdf098606efc3b8fb8f038fe4bce6c101efefbe8aa77dd2e3c8b9398eada0f722a29b93e10bb68986cb0ae4e3cd970a95ffe2d103cca199dd03b1fff69b01c5a0c1f176aec39352000801a00110f4ae9508af938b08000901a0019982dd60e8b72db68d1ebd9113bbe10cb1d512000701a001e2c302000601a0011f0f8d03001a01a001e201020000000f9d2bef098603938c85d79101f1edd09ad77ed7f3948939caeec3a722c6c2a8b10bc2968dbb0af09ac3c731000701d00188ebed03000601d001c6f1c0c15ce895c908000901d00186a3a508b881fb07000a01d001a4ed60e8b72de69d1ebd9113d0b10994b911001101d0019d01001a01d001d1010100001b030519150305133f030302010f0601010212000000010c12051a0511071818100d0e040101102c000a01a7010f9f2bf109860393c0fee59b01f28db2bcdd7ee8c58dc339d2b6d7cd22cb879afb0bc3d7dea90af1d1b2ad06e9cea8a503d0c5e68f02a39a8db701c78bd0ab5cf4ae833a9ee98b1abcc7851188c1f708b98fe903e48a9302a2b9a5019ab98f60e8b72dec9f1ebd9113d2fb0995d3068c9d02e2d301d4e56fbb32d51eb31e0f9f0a9109c70983038101e701a5694d372321150f0b07050301130fcf0101019d00330101000100
      (by decide) ⟨923, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block32 (.nil))
      24 1641 0x11d502000dd92aab09861f9490c1f69f12d8f0a7c6f908bfd5fadab7069dd08d97d302eac7a8f3bd01d9c4b2928b71f99495d533e5cefe9b1f89e2cbdd0aadf6999f09e499d9bb099ce0ef8d03a1b39de90389cafaaf01b2f1b1ad71eb88913bd0bb8f63000501cf01a1caa703000d01cf018ae2e960e8b72998d909000701cf019e8102001101cf01d901001a01cf01d401020000150708220e2e012b0606090a0c12000803af01cb02000ddf2ab109861fa1e3dec6e912e188d2aabf08c3b2bcd99106a0adc68e9502ebe6949ddb01daa3d8f89d72ab8a828333fca7bb8d1f97b1a3bb0ab2bb8be909e8bea5ed09a0e6958b03a2ea8ccf038af7b1d901b3bfe0eb729cf7e73beacaf962000501dc01a8daa103000d01dc018b9fcf60e8b729aadf09000701dc01a2f702000f01dc01220ddf03001a01dc01ca010200001a0a040c021e042b1801180311050e000000151e1b05133018020709040101010e26000b04f401f12ac3098612f9d1d2d59108cec882d59f06a8c5f0f1db02efc2d69cb501dcc1cdaad373c0ebc78d34c0b0f1e31fc09daad50ac089e3c709f5ac8b8309acf6878503a78ed981038efcd7d701b5aaefa573b2c6e954000901cd01be8a8f03000d01cd018cd68160e8b729e0f109000701cd01b1d902001101cd01f101001a01cd01ad010100002704180f040301010c23010608050514000a01cd01a502000df72ac909861381e9fdb8d708d2a4c4d3f906aba3a9e89d02f0e1c1c6d301dda0f490e573f2e1b3bb34d789aed51fcdec82b30ac4ced69109f9d0d7b509b0fbad8303a8c5c7e70390a98f8101b5f99ee373e4b6bf58000901cd01c59a8903000e01cd0192e760e8b729f2f708000701cd01b6cf02001101cd01f701001a01cd01a40102000022021701300e060103050f04240b01011016000701db01119f02000dfb2acd09861387a4efa5db08d4e29ba8b506ad8ca58cc902f1cbb3e2e701dde0b8d4f1749485a6af34e699d7a11fd6f5e7c70ac7d1f7ed09fcbeb58109b3d49bd703a9bfbcab03919c899d01b6adbeb77485d6a359000901da01c9fa8503000e01da01bbab60e8b729fefb08000701da01b9f302001101da01fb01001a01da019e010200002012170f180601010118011a10070e00000010050e12132407350809070123000b05f1010dfd2acf0986138a82a89c9d08d68186d2d306ae80e2dedf02f280acf0f101de809af6f774a4d79fe934ede1ebc71fdbbada910ac993c8db09fdf5a3e709b580d38103a9fcb6cd0391d5c6ab01b6c7cea17496a69555000901b201ccaa8303000d01b2018dcfcd60e8b72a84fd09000701b201bbc502001001b2010dfd02001a01b2019b01000601b201892adb0986139ab2fde3a908ddba8ad08706b3bbd4cbe302f4be83c5ad01dfbee8c39b7588c2f8c5359b92e5ab1ff6d889cd0ad29dadef0a86bebccb09bd8b9efd03acea94990394aeb4ff01b7e4ad9d74fa85c154000901b201dac9f703000d01b2018ec99960e8b72aa98909000701b201c5b102001101b2018901001901b201118902000504bf010e932ae5098613a8869ab3f308e3d4a3a39d06b88288e6d102f6c6e18bdf01e0ddd3edb975dbdcd7e735c0fbcae9208db0c6bf0ad9e5c2950a8dd0e6c909c3e9b3cf03af9af7c30396cde6c501b8e6fcaf75cd94fb3a9ee98b59000501b501e6b9ed03000d01b5018faec360e8b72ac7931ebd9112a4d70bcdcb068c9d02e2d301d4e51b000801b5019301001a01b501fb0101000010eb02000e9f2af1098613b8b6effaff08eb8da7a0d106bdbcfad3d502f984b7e09b01e29ca1b9dd76bfc8b0c335eeacc4cd20a8cdf5fb0ae2efa7a90a9699ffad09cbf3ffcb03b288d58f0399a6d59901ba83dbab76b0f4a73abcb0df62000501d801f4d9e103000e01d801a88f60e8b72aeb9f1ebd9112adfb0ca8c3068fa902e2d301d5d11a000801d8019f01001a01d801ea010200001b021a100c011236181401040c000000052c2806020c0c180d0407020c22000a01b9010ea72af9098613c3acd3d58708f088d4c9c906c18ef19cad02fad89c98c301e39baac1f577829096ab368ccd95e520bae1c0a30ae8f5eae10a9bf5bac509d1a5dcf303b3fcbe97039b8cc9d101baec9ad376f3b3ef3add9ce71abcc78510fe99d908a8fcdd03e48a9302a2b9a50190f99760e8b72b83a71ebd9112b8a30ca8c30692e102e2d301d6c96fbb32d51eb3210ea70a9109c70983038101e701a5694d372321150f0b070503011310df010101af00290101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,1,true⟩],1637,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block33 (.nil))
      26 2223 0xce529b709861d8c9cede0b311bac4c1ed8507f7d9a9c8eb05e8ec95f9d702d2c8b8c2f901cb91eedbaf6ab48391b130aef5e4ff1d82c6d69909d697c7b30991abbf9f08cecfe6890385e3eab502efc5a28301dcc394b56aa6eebd5c000501b801c0b9e303001101b80181cbb5569bd526bbe5178aa30c000701b801a68502000b01b801e501001a01b801b701010000138b02000cf929cb09861db9dcf7ecff11d5eafb8e9908848ddaef9705f1f8feafb302d6d9f3cfdd01cdcfc5afeb6bdab6cff530fac7affb1daff7cffd09e5a7efff099fd0939b08dc8c8fad038ac5b18902f484858f01df9c83896bcd8db13a9ee98b1ff1dbef6c001201b8019689569bd526f7f917aeaf0b000701b801ab9902000b01b801f901001901b801138a020005068201ff02000cff29d109861dc7b094bdc911de83a5f1df0887ea9cedf105f4d6b7a5f502d7f8def9fb01ceaeec95fd6c8cacbca331919feced1dbdc6a7db09e9ece2c909a3f4dfcd08e091b5ab038bfc9fef02f5b0bcb901e083bdef6bfefd875e000501b90180bfd903001201b901d2ef569bd52789ff17b9990b000701b901acdf02000a01b9010cff02001a01b901fe0100050ddd01070081000d8329d509861dd0bcfcf3a511e3be97dee3088aa7f3c2ad05f6bfb2caa102d8e2d1968f01ceeeb0da896cadd0af9731a0b095b91dc6d08cef09ecf084a509a6e2bd9908e2eaa3ff038cf694b302f6a3b6d501e0c8bab36ca09ceb5f000501d9018aacf503001101d90183fbb3569bd527968317c0b50c000701d901ade302000b01d9018301001a01d901f5010100000c191e200933061501010a000000090f071a0103200c341302011f000c04cb018529d709861dd583b18e9311e69bd0d5a5088bc6deeccb05f7b3f09cb702d997caa49901cf8e92fc8f6cbea2a8d131a7f8a9df1dcb94ffb909eeb1d59309a899abff08e496dba9038db38ed502f6dcf3e301e0eaf8d56cb0ecdd5a000501b8018fa3c303001101b801848fd5569bd5279c8517c4830c000701b801aea502000b01b8018501001a01b801f10101000012c102000d9d29ef09861e8bd0a3d0bb1286fcfbe3bd089ab8e6e7b30682a9d3f6bf02de92f7cd9101d28bae94d76e85f9da893282da9da71e81cfdeb10a80c59fbb09b9abddc708f4abf3a103938ec9ed02fc8ed18b01e488e3ed6df8abb564000501b801cab2eb03001201b80182ed569bd527e49d17efab0b000701b801b4bd02000b01b8019d01001a01b801c001000504e201b902000da129f309861e94dd8c8697128cb7edd0c1089cf6bdbbef068492cf9aeb02defce9e9a501d2caf2d8e36ea79dccfd3291eac5f31e8ad9c3c50a83c8c19709bc99bb9308f784e1f5039488beb102fd81cba701e4cde0b16e99cb995e000503a701d4a08703001201db01abb1569bd527f0a117f6c70b000701db01b5c102000b01db01a101001a01db01b8010200001027230106181701020c05060c0000000c17124004051821090104020c22000a0aca010da329f509861e99a3c0a185128f95a6c783089e95a8e68d0685878ced8102dfb1e2f7af01d2ead4fae96eb7efc6b73299b2da991e8f9eb68f0a858a928509bdd0a9f908f8b1999f0394c5b8d302fdbb88b501aedcbba16eaa9b8b3a9ee98b1abcc78563001101cc0186bfd3569bd527f6a317fa950ca8c3068c9d03b68315000901cf01210da303001a01cf01b50101000008060903181c18140c122a010c12000706840112a302000dad29ff09861eb083c5a7ab129ce8c397cd08a4afc1b9a30689cdc187ef02e1bac0bde101d489c0a5876f8b89a5d932bf9bbfd71ea5f6f3810a8cd2a6ab09c4e2d3f708ff8fadf10396f69bfd02ffdab9fb01e69cd5fd6efdaac53a9ee98b20f1e7db0ff191836b000d01bb0187a4fd60e8b72894ad09000601bb010af9f503001101bb01ad01001a01bb01a201000501bb018d02000db92a8b09861ecba9fec8bf12ad9998ded908abe8c5b6d7068f88b2f4f302e3f897929d01d5c88df1ab6feef4feb532ecccb9bb1ec194a2bd0a95dc8bbf09cdabecdb098799f9ed0399e3f9c90382b3a8cf01afcfb48d6fe189f13ac591af62000501bb01fbcac703000e01bb019ec960e8b728b8b908000701bb0183e102001101bb01b901001a01bb018c01020000128902000dbb2a8d09861ecff0b2e3ad12aff6d1d59b08ad87b0e0f5068ffcf0c78902e4ad90a0a701d5e7f093b16fffc6f7ef32f494cde11ec5d995870a979ddcad09cee2dbc10988c6b197039aa0f3eb0382ece5dd01afe9c3f76ff1d9e33acdebfd1abcc7850ffdfac570000d01bb0188b2eb60e8b728bebb09000701bb0185b302001101bb01bb01001901bb011288020005038e01f702000dc52a9709861ee6d0b7e9d312bdc9eea5e508b3a1c9b48b0694c3a4e1f702e6b5ede6d901d786dbbdcf70d2e0d7913399fdb39f1edcb1d1f90a9ee5f0d309d5f585bf098fa4c5e9039cd1d79503858c97a301b0ec938970c4e99d3af9b18362000501d30189eabb03000e01d301989560e8b728dcc508000701d3018dcd02001101d301c501001a01d301f601020000010412140a2d020118240301030202021016000702fb0111e902000dcd2a9f09861ef8ea88d58b12c8bfd1ffed08b89cf6dd830698959baacf02e889d29f8101d885e4c5e77195a8bcf933b89e84b71eeec59ca10aa4ecb48b09dbd0c0d70994d6a391039ec5c09d0386f28bdb01b1d4d2b17187a8e53b9c9bbb63000501bb0193aab303000d01bb0189e99d60e8b728f4cd09000701bb01949502001101bb01cd01001a01bb01e80102000011df02000dd32aa509861f86bda5a5d512d0d7fce3b308bbf9b8dbdd069af2d4a19102e9a8bdc99f01d8e58babf971c79ea9a733cef6c1a91efc93f3ff0aa9b1a6d509dff58d890998dbc98f039ffcaf8303889ec38501b2a381ef71b998bb3bb6aba51abcc785109abaad08a8fcdd03e48a9302a2b9a5018aa68360e8b72986d31ebd9112a4d70b998b068c9d02e2d301d4e56fbb32d51eb3220dd30a9109c70983038101e701a5694d372321150f0b070503011311de010201be00310101000100
      (by decide) ⟨818, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block34 (.nil))
      26 2208 0x1d070822031b1810200208020b020e000803aa01158502000c9728e909861bdae2f9c8f110d08895def70bf085eafad507c7a6cfd9d905c5adb1f4fd02c2b7c59df301c1baf6abc565ab8790db2e87f7cdb51bd1c7e1d3099b97f5f108d9cfde95089a8af8a302f39aca8702de83d2e101dedcdfd161000901c401dfc002000a09af01e989a302a2b9a57bb5876df3c524d1971ebd9115fdc116000701c401aaa502000501c4013cf31eb3230c9707001901c40115840200080ae90114ed02000c9f28f109861becfccab4a910dafdf9b8ff0bf7ec9ff1ed07cca1fd82d105c8ffa8bdd502c48ba9d69b01c2b9ffb3dd65edcef6c32ea6989ecd1be3dbabfb09a19eb9a908dfab99ad089fbcd5cb02f58eb38f02dfe9c79901dfef85896100090de501f5d68d03000901f701ec9ecb03000501f701868f6ebbdd24e99f1ebd91168bf90e000701f701acbd02000601f7019b1eb3230c9f06001a01f701ec0102000014052c0512101312011803160c00000012032e140603031101170a1d0a010e24000712013c280d060104070d1c150a0b000a10a0010ca328f509861bf689b2ea8510e0b8eba6830bfbdfbaadb907cedfd3d78d05cae8a3e28102c4f59bf2af01c2f9c3f7e9668ef2e9b72eb5a8c7991bece5918f09a4a1db8508e298f6f908a295c49f02f688a7d302e0dcc1b501e0b897e55d000804bd012280e0d904000901c001ede99f03000501c001aed36edfe924f5a31ebd911693950e000701c001adc902000601c001af1eb3230ca306001a01c001e101000502fd01cb02000cab28fd09861c88a383d5bd10ebaecf808b0c83c5efa4d107d3db81808505ceba9aaad902c6c980aad701c3f8cd808166d1bacf9f2ed3c998b11bfef8dbb709aaa89ebd08e7f4b29108a7c7a1c702f7fc90db02e2c2b5ed01e1cabd9d66c4e1d364000501bd019da7e703000901bd01f0fec702a2b9a57cffdb6fa881258dab1ebd9116a1cd16000701bd01afe102000601bd01d71eb3230cab06001a01bd01ca01000602fd01af298109861c91afec8b9910f0e9c0ed8f0c87b989e09d07d698d7d4c105d0a395cf8502c7b2f2c6eb01c4b891c48d66f2dec2932ee2d9c0fd1c8882c0cb09adabc09908eae28fdd08aaa0909b02f8f6859f02e3b5b08901e293cff966e681b760000501c001a7e1bb03000901c001f2c99b02a2b9a57da89f6fcc8d2599af1ebd9116a8e916000701c001b001000607a3013deb1eb3230caf07001a01c001bf01000502f7019b02000cbd298f09861cb19cd9c79b1183f7cfaadd0c958ca6b0e707def0c6fc9305d6d2c58e9f02caa5c2a9b101c696c1b2b767e79c94a92f97d2cf871ca7e4e2d109b7f6f69b08f4e297a708b3d793c102fca0dd8d02e6c7dbeb01e493d1bb60000901b701ccaba103000901b701f88ec103000501b701b68d70cab725c3bd1ebd9116c28b0e000701b701b4d702000501b7013eb11eb3230cbd07001a01b7019a01000607b201c1299309861cbaa9c1fcf71189b2c197e107e1ae9dd0cf05d8bbc0b2cb02cb8fb4c5c501c6d685f6c36888c0879d2fa6e2f7d31cb0eec7e509bafa97f708f7cff4f308b6b0829502fd9ad1d102e7bad68701e4dce49756000901ba01d6e4f503000901ba01f9d99502a2b9a57eded170eec325cfc11ebd9116c9a716000701ba019ce102000b01ba01c101001a01ba018f01010000148102000cc7299909861cc7fcdecdc11191caebfba707e58adfcfa905db98f9a98d02ccae9fefe301c7b5acdcd568bab5f3cb2fbdbbb4c51cbebd9fc309bfbf8ac108fbf4c1a508bab5a89302fed1c0b702e8e78db101e5cac0a160000901bb01e6bbb303000a01bb01899302000501bb019bb771a4d525e1c71ebd9116d4910e000801bb01a701000b01bb01c701001901bb0114800102000001070081000cc9299b09861cccc392e8af1194a8a4f1e907e6a9caf9c705dc8db6fba302cce398fded01c7d58efedb68cb87ed852fc583c8eb1cc382928d09c180dbaf08fdabb08b08bbe1dfbd02ff8ebad902e9a0cabf01e5ef89cf62000901b701ebd89d03000901b701fceebd03000501b701afd971b6db25e7c91ebd9116d7df0e000701b7019ee902000b01b701c901001a01b701fb01000604be01cd299f09861cd5cffb9e8b1199e396deed07e8e7a1ce8305ddf6b29fcf02cdcd8b9a8101c894d3c2e768ecabdff92fd493f1b71ccc8bf7a109c483fd8b0980998dd708bebace91038088af9d02ea93c4db01e6b89cab56000801ce0120f691f104000801ce0104feb99102a2b9a57fd89d71dae725f3cd1ebd9116defb17000701cf019fed02000b01cf01cd01001a01cf01f1010100001f0103190b0c27051b022b060c12000704ad0113e302000cd329a509861ce3a397eed511a1fbc1c2b307ecc3e3ccdd05e0d3eb969102ceebf6c49f01c8f3faa8f9699ea1cca72feaecaea91cd9daceff09c8c8efd50984bdda8908c2bff48f0381bf9e8302ebbffc8501e7a5f8b55b000901b80185e8af03000901b80180e98f03000601b80195837290f92685d31ebd9116e9e50e000801b801b301000b01b801d301001a01b801e201020000000cd529a709861ce7e9cc89c311a4d8fab8f507ede2cef6fb05e1c8a8e8a702cfa0efd2a901c993dccaff69aef3c5e12ff2b4c2cf1cde9fc1c909ca8ac0c30985f4c8ef08c3ecabb90381fc98a502ebf9b99301e7cac1e37ce6cef33a9ee98b218b859969000801b8010581ceb904000601b801a9a572a2ff268bd51ebd9116edb30e000701b501a1f502000901b501220cd503001a01b501dd01000501b5010cdb29ad09861cf5bce8da8d11acf1a59cbb07f1bf90f5d505e4a5e1dee902d0bfdafcc701c9f383b19169e0e9b28f30898cffc11cebee99a709cecfb38d098a9995a108c7f1d1b70383b3878b02eda5f0bd01db96dd8b69d3df833a9ee98b1fa7e8dd0ff1918308a8fcdd03e48a9302a2b9a50180e68b569bd5269ddb16f89d0ca8c3068c9d03a3bb01d4e56fbb32d51eb3210cdb0a9109c70983038101e701a5694d372321150f0b070503011313cf010101b200330101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block35 (.nil))
      24 2130 0x3019012b02030e041b100102080d000505be01120f1b13050c1f04180118030b01090110000013000b10c301000bcb289d09861aadefb9cc9d0fe8a9a2c7ab0ba5f8f48eb1079892e194e505a2e38bc2b903e1fdd1afbb02b2dbcb86f702a198979cbd01b883e09de10183b9c4deb360b2dd89bf3dabf5b4cb2be8c1ca911aa58ddfd708e1d9f59d08a3aaebf107e6f2c1e702e18ea3fb02ccfbc0cd01d3eefbfd75000501eb01cfd3ff208cf7d113a1ae9709c1d9cf04cafee702cc8ce775b2fb6ed9cd22eccb1ebd9114f4ad26000701eb0195c102000501eb0139f71eb3270bcb07001901eb011789010100002002100a12052c0101020f0a1a0a0a0101011219000a0bba010bcf28a109861ab6fca281f90fede494b4af0ba9ec8ec9fd079ad0b7e9a105a4cc86e6e503e3a484edff02b3c5bda38b02a1fc82f59901b8c3a4e1ed0183e6f5d89760d480fcb32bf7d1f2dd1aae97c4eb08e4dd96f908a698c9bd07e9cbb0bb02e28898bf02cdeebae901d4b88ed96f000501cf01e884f32098829d13a881ab09c4fe8304ccc9bb02ccffbb75dbbf6effe922f8cf1ebd9114fbc926000701cf0196cd02000601cf018b1eb3260bcf06001a01cf01f901010000000bd128a309861abbc2d69ce70ff0c1cdaaf10babe5dbe7e3079befa393bf05a5c0c4b8fb03e3f79ecda102b3fab6b19502a2adf8e1c701b8e38783f30183fdce958960e4d2f5ed2bff9a87831ab2dcb7b508e69ee7e708a7cfb8a307eaf7e7e502e2c592e102cea7f7f701d4dcd8877ce6cef346f49dad209dc7c313abaaf509c6d09d04cdaee502cdb8e575efe16f92f722fed11ebd9114ff9701a0000701e401979302000601e401951eb3260bd106001a01e401f101000507fa010206271d1705160101180f09010e0e000908840116e302000bd528a709861ac4cfbed2c30ff5fcbf97f50bafd8f6a3af079eacf9e7fb05a7a9bfdda703e59dd28be502b4e4a8cda902a391e4baa301b9a2cbc7ff6185f6e8e12c8eaaafcf1abbe69cc908e9a289c308aabd95ef07edd0d6b902e3bf87a502cf9af29301d5a5eae36d000501c9018ccea120a8d28f13b1fe8909c9f4d104cef9b902ceabb97698a56fb993238ad51ebd911586b326000701c901989f02000601c901a91eb3250bd506001a01c901e201000604d901db28ad09861ad2a2dba38d0ffe94e9fbbb0bb5c5ddfce107a289bbe6d505aa86f8d3e903e7979fa9cb02b68393f7c702a4a7c5ffad01ba81f2ae9161b7ecd58f2ca582ecc11ac9b4f4a708ede6fc8d08aee1e2a107f1d5fcb702e4f5f68b02d0c7a9bd01d693c6ed68000501ca01b197cf20b9a28113bbfae70a99a7f905a5db8102cfd7b776d58b6ff2bd239cdb1ebd9115919d26000701ca0199f102000501ca013ac71eb3250bdb07001a01ca01cb010103000608820116a102000be728b909861aedc994c4a1108ec5bfc2c70bc19fadafc507a9c2bfe48905afc1eac0ed03eb8ab9e59702b8c0eacc8301bbc0bffab5629bd8adeb2cd2b3e6a51ae4d2a3e308f6f0e1a108b7aafb8507f9e0c8b302e7e3d3d702d3a0989101d7eeff817ce6cef347faaaab20dac1e513cff4a309d8d8bb04d689b302d2afb377ced76ac2b523c0e71ebd9115a6f10192000701c6019d9502000601c601831eb3240be706001901c60116a00102000015f702000bf328c509861b88efcde5b5109ef69589d30bccf8fce2a907b0fbc3e1bd05b4fcdcadf103eefdd4a0e302bafec1a0bf01bcff8dc6d962ffc486c72cffe4e0891affefd39f08fffac6b508bff493e90881eb94af02ead1b1a302d5f986e501d9cab7956d000801bd0120fbe1c904000901bd01dae9af02a2b9a578c8a36baed923e4f31ebd9115bcc516000701bd01a0b902000601bd01bf1eb3240bf306001a01bd01f601000506b8010bfb28cd09861b9b899ed0ed10a9ebf8e3db0bd4dfb1d9c107b5f6f18ab505b8ced2f6c902bcd2a5d8e701bdfe96cef163c28becaf2d9e85b1a11b92839dc709868189ed08c5cfcf8108879cf1d702ecc59aab02d7defb9d01dadcdccd5d000901df0191f6e103000901df01ddfed702a2b9a57999ab6bf6f123fcfb1ebd9115cafd16000701df01a2d102000501df013be71eb3230bfb07001a01df01db0101000010541e1a120603020e060a000000012613060c78092909140a1e000a04e0010c8728d909861bb6afd7f28110ba9cceaae70be0b9818ca507bdaff587e905be89c4e3cd02bf8ffcada301bfbce49b9564a5f7c58b2dcbb6ab851bada0cd83098f8aef8108ce98e7e5088fa7bdd302efb2f7f702dab7e9f101dcb894e15d000901c001b396c503000901c001e2ded303000501c00192f76ce39524a1871ebd9115e0d10e000701c001a5f502000601c001a31eb3230c8706001a01c001b50101000015a302000c8d28df09861bc482f4c2cb10c2b4f98ead0be6a5e8e5d707c18cb786c305c0e6fdda8f02c0aee7d7c101c09c8b81a764d7edb1b92de28ee7f71bbaefa4e10993cfe1cb08d2bdb4970893ace3d102f0e9e6dd02dbe4a19b01dda5f0eb66000901dc01c3e6b703000901dc01e58ed103000501dc01cfdd6d99a724b38d1ebd9115ebbb0e000701dc01a7c702000601dc01c11eb3230c8d06001a01dc01a2010200000f0316020a0d2808011813070a0902021016000501c901010700810000159702000c9128e309861bcd8fdcf8a710c7efeafbb10bea9983a1a307c3ca8ddaff05c2cff8febb02c198d9f3d501c0dbcfc5b364f991a4ad2df19f90c31bc3f989f50996d383a708d5ab91e3089685d2a502f1e3dba102dcd79bb701ddef83c77ce6cef33a9ee98b21cef1830ff1918308a8fcdd04e6d9a502a2b9a57af8a16dbdb324bf911ebd9115f2d70ca8c3068c9d03a8d301d4e56fbb3cd51eb3230c910a9109c70983038101e701a5694d372321150f0b07050301131596010201c400290101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,1,true⟩],1423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block36 (.nil))
      24 3162 0x1000601f60119a5af9ba6b90f96b5f6e3ef0aebb8e790bd06f2f5cda1e118000601de0103cebdcd85bf06000601d8010295bec7e9d906000601d2017e90e6bbd705000501cd013aee9ee08f05001901c8010503c7010a01c3010503c7010501be0101bfd98dff05000703c7019afddb0188f6c0ed08003d01aa012d0b8f03001a03ef0197010ccd024bf08dd1f3ab0b8f27e109860587bcd2a1a502a6a799e0cb01b0cadca0ad5cbfc2cdf32a85cce99d199cfaf2ab08b4a8fbb907f8bceffd07bebdc5fb02d2e9cfff02bfbf97a901cba5e399500005048601e1f6b31ee6d8dd12bdceeb0990b7c304b39efb02bed4fb70d2ff6a9ca921b88f1ebd9114888926000702c501858d02000602c501cb1eb31f0b8f06001a048601cb010300000a2211060106111918240101050313000614a80113050c07173103120323010903010e000b1db6010602b50119aebc83dc950f9bf0e8d0f30aefac81cc8906f5b3a3f69d180006029d0103cfe480c4830600060297010296a2b3c2b50600060291017ebe97b5bb050005028c013b83b5cc930500190287010503da010a0282010503da010501fd0101c09e8ac305000703da01cf9daf0189a7e2f908000503da01d5a9fb57b0cacd4fb5d58f43faa7a7408a83c113000503da01c589e52de2cbd307000503da01f1e3a91d9098ef1d8feca30b003101c1013701001b01c10119830104050101100920010b00050b01111005030103010101010118054c8bb48b94bf0b9327e509860589a5cdc5d102a7918bfcdf01b18aa0e4b95ce0e6c0e72a94dd91e919a684d7bf08b7ac9d9507fbaacdc907c196b4cf02d3e3c4c302c0b291c501cbeef5f57ce6cef343faa7a71ef1e3a912c4a1ff0993dbf704b4e9cf02bfc7cf70fbc36ac2c521c4931ebd91148fa50183000802950199010006029501df1eb31f0b9306001a03bf01c101000503bf0106029a0119b382b7f7830f9ecea1c7b50af1a5cee9ef06f6d28fa0bb18000602820103d0b79aa3a506000601fc010296d4a9aee306000601f6017ed4eff2ad05000501f1013b8e81829505001901ec010509d3010a01e7010509d3010501e20101c0c0c8e505000609d30191e9ad990189c0b308000503a1015ce5f9ed57c0a18b08000509d30186bfe14095c2f73a9ee98b30cde4b32deae6d529ccefd11ef7a8cf1d95b5d91f003101aa01360b9503001a02fd01f901000502fd019987a7e5890b9527e70986058a9a8b97e702a7c6858ae901b1aa8386bf5cf1b8baa12a9ca5a68f19aac9ca8908b8edee8307fce1bcaf07c2c2ebf902d4a0bee502c0ebced301cc93bfa34a000501d30186bfe11ef7a8cf12c7cbc90995ae9104b5cef902c080f9718fe56ad5d321ca951ebd911492f326000701d30186df02000601d301e91eb31f0b9506001a02fd01bc010005109e010601d80119bc8fa0acdf0fa48993b4b90af598e9a5bb06f98fe5f4f718000601c00103d1ddcde1e906000601ba010297b89587bf06000601b4017f82a0ec9105000501af013ba397ee9905006501aa01270b9903001a038001e5010cbd024cb4ade1869d0b9927eb0986058c8386bc9302a8aff7a6fd01b1e9c7cacb5d92dcad952aabb5cedb19b3d3af9d08bbf18fdf07ffcf99fb07c59bdacd02d59ab3a902c1dec8ef01ccdcd1ff50000501d6019ef0d51f82b39b12ce9edd0998d2c504b799cd02c0f3cd71b8a96afbef21d6991ebd91149a8f26000701d60187eb02000501d60137fd1eb31f0b9907001a038001b20103000018c9020009000601d80119c9e2bcfda90faca1be97ff0afb85d0feed06fceca7f3d118000601c00103d3d79affcf06000601ba010298cdf6ccc906000601b4017fc6aaa2e705000501af013bc2fa909f05006501aa01270b9f03001a03ca01c8010cab024cdda7b6f7fb0b9f27f10986058ee0bfb2d502a9cee2d19b01b2c8eeb0dd5dc4d299c32ac28e8bcd19c1a286fb08c0b682a90883f3e6ad07c9a180cb02d6d1a28f02c38b809901cdcaae8950000503d501c3ba831f93838d12d89bbb099dc99304b9c9cb02c29fcb71f58f6bb59921e89f1ebd9114a4f926000702a00189bd02000602a0019b1eb31f0b9f06001a03d501a401040000641231061314160606141610000c078c010602a00119dbfc8de8e10fb797a1f2870b82ec85f6850781e7d59cc90592b2b5fbad03d6a481fcd724000601fc01029a95cdfe8106000601f6010180a18c96af06000501f0013beda7e8a705001901eb0105078e010a01e60102a39a8db705000501e10101c2f6f99701aedcbba10193d4bbd3018b9e8db57ce6cef35dfbc8ef58cdabb94fb5d58f44f49beb40fcfddd3a9ee98b319c93f134003501b501330ba703001a03a201a3010d04020202110d030b01090404010210091812054d93f4a9baa30ba727f9098602aba2c789c301b3c7f7b8f55e8799ffab2ae0aedce519d3b5d1a308c6bcc5e10889cfa1c507ced2ddf302d8c58b9702c4f0f4d101cedcd3c17ce6cef344f49beb1fa998a512e5c1e309a491fb04bcdef302c484f372c6976c81d12280a71ebd9114b3b10186000701ed018bd502000601ed01c31eb31e0ba706001a03910191010300000102310c6018030601021e19070b1300080cb3011891020004000601d90119e588f69ebd0fbcd293df8b0b86dfa0b1d10784a5abf18505949bb19fd903d7cab5bb9b24000601b501029af9b9d6dd06000601af010180cebd909306000501a9013c82bed4ab05006501a401270bab03001a03bb0190010c8d024daf9ae2dbb70bab27fd098602ac8cb9a5d701b487bbfd815ea8bdf29f2aefbf85b119dcbfb6b708c9bfe7bd088cbcff9107d1abccc702d9beffdb02c5e3eeed01cfa5e69d4a00050297018cccdf1fb4a2f112ec94f709a7b6af04bea9c702c4f7c772eedb6ca7ed228cab1ebd9114bacd2600070297018ce1020006029701d71eb31e0bab06001a03bb018801040000090110030419020c08562232080e020110000000080608140614122b27190a24000714010117082915050e0a170f0a010c0d000c0ade010601de0119e9cfaab9ab0fbfafccd5cd0b88d8edcfb70785c4979ba305958feef1ef03d89dcf9abd24000601ba01029babafc38b06000601b4010180e595cd8506000501ae013c8d8a8aad05001901a9010508fc014c01a4012801001b01a4011887010c87024dbcedffac810bad27ff098602acc1b2b3e101b4a79e9f875eb98febd92af78799d719e184a98108cb81b8ab088df3edf707d2d883f102d9fbf9fd02c69dabfb01cfcaafcb4b000501d40198e5991fb9e89712efbec109a988c904bf8ef102c5b0f17382fd6cbafb2292ad1ebd9114be9b26000701d4018da702000601d401e11eb31e0bad06001901d4010c83010300000007000601d90119f7a2c789f50fc7c7f7b9930b8ec5d5a8e90789a0d999fd0597eda7e8b103da979cb8a324000601b501029cc191889506000601af010181a99f83db06000501a9013cacecacb305006501a401270bb303001a02fb01ed010bfb024de5e7d59ddf0bb32885098602ade09dddff01b586c585995eeb85d8872b8ddfd6c919eed380df08cfc6aaf5089298baa907d6dda9ef02dbb2e8e302c7c9e3a501d0b88bd57ce6cef345bdaec71fcab88912f9bb9f09adff9704c1beef02c6dcef73bfe36cf4a522a4b31ebd9114c98575000701d7018ef902000501d70138ff1eb31e0bb307001a02ef01f60103000017bb020009000601d9011a92c980ab890fd7f8cd809f0b9a9fa4dbcd0790d9dd97b1059da899d5b503de8ab6f3ef02b09df4b2bb029eecd492a901b6c592d1bd0182b1b1f1873c0005019d013cecb0f0bf050065019801270bbf03001a038901ba010be7024eb7db81819b0bbf289109865fcef1b0e32bbb90d0ad1a89f0b09b08d8d09089089ae1d38d07dee7f5eb02dea0c6af02caa2d1f901d293c3e93e000501f10186c1a31febd7ed138db4db09b7ecb304c69eeb02c9b4eb74b9af6de6f922c8bf1ebd9114ded926000701f101929d02000601f101bb1eb31c0bbf06001901f1010bdd010400000f010202530b0101090708160e0d0e15000a01e0010bc9289b09861aa9a985b1af0fe5cbe9d0e90ba3ffa6f0cb0796f3f5eac705a1eecdf0a303e1aab7d09902b2a6d1f8ed02a0e6a1b08f01b7e3fdfbdb0183a2eca1c160a28b90853da1a9fec92be0f9b5eb1aa0c8ed8d08e098a4af08a1f3fd8b07e5c68abd06e9cea8a502e0d1a9d902ccc283bf01d3cab2cf7ce6cef346c3bbc52087b2ab139e84cd09c087b504ca99bd02cbd3bd759ed96ec6bf22e6c91ebd9114f0df0ca8c3068c9d0394fb01d4e56fbb39ed1eb3280bc90a9109c70983038101e701a5694d372321150f0b07050301131791010101d600270101000100
      (by decide) ⟨711, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block37 (.nil))
      21 2326 0x1a33010c02070219320b0701030d000710f8011406061208020a261304210e04170e000c10e4011ec3020004000601d30117bda8b4cccf06000601cd010a87ff84a0eb06000c01c70103adaaac8af906000601c1010281cccdd3af06000601bb01758bc69aa105006a01b601260aa903001a039501c2010fb50246b7f99de5ed0aa926fb09860e8b989fc7c906b3d0ebb7e704d9888ac2c302919af992cd01a3f6c8d7fb55eeef9be52783ecde8b17b5c19eed07e795dfcf07afceddab06f9e3c09d02bac4f4b902a8cbeadf01bcdcc5ef7ce6cef33ef497a51ccc8acb119486ad08bcd795048aef9d02a7e99d68c9b962cddf1f85a91ebd9112cfff08bbd1068c9d02e99b0190000601df01cd1cd5210aa906001a039501a101000810f2011e8f020004000601dd0117cafbd19d9906000601d7010a8debebfa9d06000c01d10103afa3f9a8df06000601cb010282e2af98b906000601c50175cfcfd0f705000501c00136f1fabfaf05001901bb010506b4014c01b6012801001b01b6011e8e010f8b0246e0f2f3d7cb0aaf278109860e93b0caab8f06b7adadb6c104dbe5c3b9850292b9e4bceb01a4d5efbe8d56a0e58893279ac59afd17c38ff6cb07ebdad29907b3f3a9dd06fde8e69b02bbfbe39f02a9f8a28901bdcaa1f97ce6cef33f98e0d31cdcdabd119e838b08c1cde3048d9f9b02a9959b69869f6387891f97af1ebd9112dae908c0c7068c9d02eaed01d4e5698d33eb1cd5210aaf019d001901d6010f87010400001c8b02000a000601d8011898a8c8e5e706000601d2010aaeff8cf4e306000c01cc0103baaaaefca106000601c6010289b382cac706000601c00178d1afdc8905000501bb0138a5fcd5d105006501b6012701001b01b6011c8a010e890248c8f9dab1b50ad127a309860ec1e59289f106ccb9ce84bf04eba1dbadfb0299bdefac9501a8f1f680f358bbd698ed289b8ff4831890a392b50885b6b0e707cc9885a30794dc92e502c48881e102b1c9b0f701c2b881877ce6cef340e880ad1dbaf4c311d6c5f508ddc39d049ad9e502b0e3e56bdee165cbf71ffdd11ebd911398970ca8c306b2dd02f49301dfa56fbb35951cd5210ad1019d001902ab010e85010400002802010a0c151a1b0211051100050de501060abf010503e0010602960118a5fbe5b6b10600060290010ab4ebf4ce9506000c028a0103bca3fc9a87060006028401028ac8e48fd106000601fe017995b992df05000501f90138c5def7d705001901f4010503e5010a01ef010503e5010501ea0101b893bec701aedcbba1018bbfc2c30183c4e3c57ce6cef358e2cd9f53daa8894fb5d58f418cc9db3db194ed3a9ee98b2ebfebc12beca19729ccefd13c003501b601350ad703001a03b101e1010df10248f1f3b0a3930ad727a909860ec9fdbcedb706d09690839904edff94a4bd029adcdad6b301a9d19ce78558edcc859b28b1e8b0f5189df1ea930889fba3b107d0bcd1d50798e1b8e302c5bef0c702b2f5e8a101c3a5dd915c000501fb018cc9db1dcbc4b511e0c2d308e2b9eb049d89e302b28fe36c9bc76685a1208fd71ebd9113a38126000701fb01f5e502000601fb01b31cd5210ad706001a03ab01050d9f01160c020e081901181313060418020606040402011415000a03bb010601e20118b3cf8286fb0ed295e7d0fd0abad8dca7c712000c01d00103be9dc9b7ed06000601ca01028bdec5d4db06000601c40179d9c2c9b505000501bf0138e5c199dd05001901ba010503c0010a01b5010503c0014201b001290add03001a03c501b9010ddf02499aed8694f10add27af098606d3f2d281f304f0dccd9aff029bfbc680d101aab0c3cd97599fc1f1c928c8c0ede718abc0c1f1088ec095fb07d4e19e87079ce6dee102c6f5dfad02b4a29fcb01c493b99b560005029501b193891ddc94a711eabfb108e7b0b9049fb9e102b3bbe16cd8ad66becb20a1dd1ebd9113adeb260007029501f7b7020006029501d11cd5200add06001a03c501dc010300001202040e0703180907071915280a010110160005140122020e0a0a0d06260517191404010e0f000b06c1011b87020004000601e70118c5e8d2f2b30edd8bcbab850ac2bf919edf12000c01d50103c0eab0b4f506000601cf01028da69d869306000601c9017ab4a4bcfd05000501c401398feef1e505001901bf0106e9cea8a505000a01ba0102a39a8db705000501b50101ba84f2b505003d01b0012a01001b01b0011b86010dc50249d1b9f8d7990ae527b7098606d8edffaaeb04f4aec3e3d7029dcfaab8f901abafccd5af59e289d7b128e6e1beff18bdd48c990894c6d9b307dabcd99f07a298bc8902c8e9c8b502b688948301c5a5ded37ce6cef341e1f4f11df2a9bf11f7e5d908edf9a104a2cf8902b5a1896da9b5678b8320b9e51ebd9113bca30182000701d201f9cf02000501d20135f91cd5200ae507001a038201c30104000001070081000a000601d30118eee2a8e4910ef5d4cbd5d70ad485c8aaf512000c01c10103c6d7988ea706000601bb010290e7c1d5b106000601b5017c80c0e0ff05006a01b0012601001b01b0011a99010d9d024acca6faacb30af727c9098606e483c5a6f904fcc6eec79d02a1abecb7d301adcdc187e55af7eb9cbb29aaeaf5d518e6c093b308a295b19107e7aabeb507aea8ae8302cd8e94e702ba8dba8101c7eef2f17ce6cef342cfd0fb1ea499951295dbf308fcdd8b04a9df8302b9a5836edfe768b78120eff71ebd9113dce10182000601fd0102fec503000501fd0136d31eb3200af707001901fd010d8c01030000021a150231110c12041301021200061201150518111e10120f240408010c0d000c038c010601d8011985c2adeab70f83a7e8a6a10adde5cabff312000c01c60103c9f798ead106000601c0010292e18ef39706000601ba017cf1fb91b905000501b5013aa48ee68105006501b0012701001b01b00119e1010cf9024b90c789bfa50b8127d3098606ea9dddfa8f05818da2e28b02a3b4c9fe8501aeecacb2835bcb84fbdd29d0d3db9318fd98d0a508a9ddc5b707eebce8b307b586c2d502cfbef89102bcacebc701c9a5e1d77ce6cef3438ccb9d1ebff3d312a6abe50984f88d04add9d502bbc3d56fc5916996c7218e811ebd9113eee70ca8c3068c9d0381a301d4e56fbb37851eb3200b810a9109c70983038101e701a5694d372321150f0b07050301130cf0010301b400210101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 235 0x118d0200050601fd0100050601ed0100051a01e1020728130317040219131207050c0f00054d01cd0100050601bb0100050601b30100050601ad0100056f01ab0203020501010107170140085f15042e111c06120510a91800053501a5020f1c14090b22010101300d0202030401100502000010a302690e2e031503160101171009030e04020101120510a1300005170197021320016c070503010c0104040c0510950203000010890201000010831e00050601fb0100050601e70100050601e50100050601d3020100000fd102040f14210f1c0401181403010c01060203011205021d00430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_11Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block39 (.nil))
      35 341 0x1301000501890113810200054e01f902300c4005020130020d02010302020e0512f71400052f01f502120704040c4504110628010c0e00063501c5021818180413010f040515031107040f06100512c31600053501bd0100053501b902070f0e04182f190c0c0d05070c0502000012a5022003010f091818150312051c09030901100512a302030000128f02010000128b3600050601f90100052301eb022f19170129050101180c0504100103040301120511e91800052701e10100050601d70201000011cd02130518070e3201170118050d03020101100511cb1c00053701b1022908181413020202030f09180206050206010201160005540111a70206024107150101010a0f130503090c01100511a51700051d01a102050201140c210860130401141c030b0901011205119f02030000119f021303030115030f0918110401021404180d0202081405023600450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block40 (.nil))
      36 287 0x15e10200051e01b9020b0607180924141f17010d0103060101100502000015a702010000159b020910041b2e1b18040701050601010e0515990243040118040f011c181602180d04070110051597020500001589021604021602090c1b180c042513010e0515856000051b01f1021105021804122b0202110a0810160201100514ef0203000014e5021816060f211111052001020212010101100514e3020504151e171204072c0d05070c0504000014cf4500050601c301000506019f0100050601930201000014850700051d01ff021b1918101807190413030a0d0c0513fd1200052301f50100052301e70240081404300711181305050a050101010101120513e30203000013e11e00050601d30201000013bb02010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block41 (.nil))
      36 382 0x19e9020608081e13160131190207030c010e0519e50209010e0802150c271602150f010c0e0519e302050000199d020100001989020402040e050104182d1b0414020a01050403120502000018ff4e00050601eb0100050601cf0201000018a9020e030302021e050d164a021003040e0518a51a000519019702080907140b1001482401010304040e05189102030000188d021a0b0d0f072f03181802080409020e05188b020e051717060c1e0601181602020b04060101400005560117f30200050601bf020100001797021d18041a010c091406190e09031006011005179302030000178f0212060101021104015b04011a150102011005178d02050213050414021002046e08022e020f0406120504000016ff02090a02021604182907181107030e0701100516fb6600052101f70100052101e70206110f281104030e0919020c07020101100516e50203000016d10201000016a50215010623040819110601041301180c090202120516a30203000015fb02014100450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block38 (.nil))
      14 1324 0x1602190b0b010e0c1305131d020b030310000803c20104022f03150201090e011818020a0404040112000d03c201fd020003000601d801178fe8aac08306000601d20109f4befff6ef06000c01cc0103a6eaaad2a506000701c601fdd9b397e305000601c00173a8d1b9ad05000501bb0135e8a6819505006501b601270a9503001a03cc01fc0110850245afb8ffc0890a9526e709860deff1e6a6b506a79cba91bb04cffba28ce7028d89be85e901a1b8f283bf54c8bbdda126b89b938f178890a58907d885b78307a1aa89af06eca796f902b5e3ade502a48d87d301b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908aca1910482f9f902a3abf966fee5618ed31ec9951ebd9112abf308ab9d068ed102e3df01d5b9698d32e91cd5210a95019c001a03cc01fe01040000071b1502011873010216021604020b0601051700061801020402021a151b0c0c14040e0a020a02080312000c07c0011fe9020004000601e2011794aededaf106000601dc0109f6b8cd94d506000c01d60103a7bdc4b1c706000701d001fe8ba9849105000601ca0173bfa9f69f05000501c50135f2f1b79705001901c001050396010a01bb01050396014201b601290a9703001a03b501e8010ff70245bd8c9c90d30a9726e909860df2cf9f9cf706a8bba5bbd904d0efdfdefd028dbeb793f301a1d8d4a5c554d98dd6db26bfe3a7b5178cd597d307d9c787f107a2e0f89506edd3cea302b6a0a88702a4c6c4e101ba93b1d154ced0df3e86bb9b1c9a9af510f6909308adf3ab0483dfa302a3e5a367938761a1e11ecf971ebd9112afc108acef068feb02e4a501d5e3698d32f31cd5210a97019c001a03c601f4010400001fc30200090006029201179dbbc790cd060006028c0109faabe7d0a106000c02860103a8e3f7f08b060007028001feef94dced05000601fa0173ecdaf08305000501f501368888a39b05001901f00106e9cea8a505000a01eb0102a39a8db705000501e60101b088f2cb01aedcbba10185afe7d77de1e4917ce6cef354eff0c3508485c54fb5d58f23003901c7013001001b01c7011fc2010207022411090501031c0208020102020101120545d8b2d5b1e70a9b26ed09860df88a9189fb06aaf8fc909504d2d8db83a9028ea8a9b08701a29898e9d154fab1c9cf26cef3d0811795defce707dccaa9cd07a5ced5e106f0acbcf702b79a9ccb02a5b9befd01badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708b197df0485a9f702a4d7f767bbcb61c7fd1edb9b1ebd9112b6dd08b09306929f02e5b101d6b7698d33871cd5210a9b01ae001a03ef01e1010400004402020b030a1305022b03160101180e05020301140000000e220e060416150201052d1401020101102e0007300106150308021808270130021002010103101100051801070101191301010201130201561f331901011213000e0394010601d80117b8e280b1e106000601d2010a8685b7838506000c01cc0103acd792abd706000601c60102819ad7e78106000601c00174f4edddaf05000501bb0136c7cce7a705006501b6012701001b01b6011ed3010fb50246aaa68195a30aa726f909860e88bae6d18706b2b2808dc904d893ccf0ad0290e68084c301a3d6e6b5f555de9da2ab26fca4c9e517b0fcaca307e5d48ee107ae97eec506f8b788f302ba87fa9702a892add101bcb7fcc17ce6cef33ee7feeb1cc6c5a51190dce308bb84fb048a89f302a7aff368b59762bad11effa71ebd9112ccb108b9ff068c9d02e8d501d4e5698d33c31cd5210aa70a9109c70983038101e701a5694d372321150f0b07050301130fa9010301ba000f0101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1297,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 255 0x118d0200050601ff0100050601ed0100052001e302130803160413050f080111071811100708011400064b01cd0100050601bb0100050601b30100050601ad0100056d01ab021c18100102100d110416200114010e0510a91400053301a702340d010204300f0918171202050902090302120502000010a302060823010612121e1417090508080e0510a12e00051b0197021c04141c041110231809020104060102100510950203000010890201000010832200050601fb0100050601e70100050601e5020100000fd502010201042c180c08040b25150101010110050fd3020300000fd10203151a3203111a030b02060205010e05023400430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1297,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block44 (.nil))
      35 361 0x1301000501850113810200054a01f9020e0e183b0802030d2203110302010e0512f71400052b01f50206041841052b02070707010204020e1100053301c502240c3d220b030a0406050a0512c31000053501bd0100053501b9020d071c080c28051b180902040601010212000501f30112a502100c181038060f031d0d05020c0512a302030000128f02010000128d1f00055701fb021c1301180612171401010201150318041401120511f91800051b01ed0213090825072d031404130e0102040108100511e91600051901e3023c0b010a021d04031818041003020e0511e11400052101d90201000011cf0206010101011009181404771d120b0f01100511cb1c00052f01b10208020a18042a022926060f010c0502000011a70215042907180f020403041f0c0a0a0501100511a52a00051701a1023335070e03141b0a060504010c05119f02030000119f020302240c0414070f0218100802070f011005022c00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1297,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block45 (.nil))
      36 297 0x15e10200051c01bb020b01200c340216021802070701080e0502000015a702010000159b02012f1b260a0b050a16010a051599020a21050a0e161307181701090802050110051597020500001589020d0117191f0b0302010a2f0c03010e0515855a00051d01f10234130b0e1305181601010f091802050d0302120514ef1800055001e5020f0e0610371918020406050402020e0514e3022a010a0b0e11071220070e020c0504000014cf2800050601c501000506019f020100001495021f01170c0d0c1e05011c2b020c0514930203000014851e00052101ff02260c0b01160f0a0104080b011a080e01100513fd1600051e01f50100051e01e702020202190190083514090501010c0513e30203000013e11900050601d30201000013bb02010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1297,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block46 (.nil))
      36 578 0xb8127d3098601eed496a791c34fc6dce2b0c14b90c789bfa546ebf1a6fa931985c2adeab717ced0b7d3b10f83a7e8a6a109a8b8bbece505818da2e28b02a3b4c9fe8501aeecacb28356ae97c49b29d0d3db9317c6e3c19308a9ddc5b707eebce8b302cfbef89102bcacebc701c9a5e1d77ce6cef3438ccb9d1ebff3d312a6abe509caf8bb04ff85d702bbc3d56fc5916996c7218e811ebd9113eee70ca8c3068c9d0381a301d4e56fbb37851eb3260b810a9109c70983038101e701a5694d372321150f0b070503011319e901010000199f020b081b1a1207110403120501181006031005199d02030000198b020d0605010a0e172a070a0c0123080403100519890205020d09020e090b0e301802070c03029300066d0119810200050601ed0100050601cf0201000018a9021d020114010e0c0b4d120f010c0518a5180005190197020601030d240202155917071a30010e05189102030000188f0208040206181d180118072b1105010e05188b020b01021819030c051f181802070d023d0006560117f30200050601c10201000017970700051d01185820250b0602010f010e05179302030000178f0271010402181303021401030b0a02010b0d220e011405178d020b06180f111015010211071a07080701100504000016ff020407011a4813420a010a0e460b0d0201100516fb5a00051b01f70100051b01e9021505042f07122c061a170a0516e50203000016d10201000016a5023a08040216020b0c0c08051205011818020e0801140516a30203000015fb02013d00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_11Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block43 (.cons rankEight1155Head1223component_11Block42 (.nil)))
      23 1326 0x208702000a9526e7098601e9d9ad87d0994df38f82c5b349c8dba8f59f45afb8ffc08918c2f3e2fcb5178fe8aac0830edbabeecad306d888a6d0bd04f3e3fa98f1029dadb7c5bf01ab9ba1a9d954c8bbdda128e1f5d389178890a5890893caddb507d885b78302b5e3ade56b000601d401b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908aca1910482f9f902a3abf966fee5618ed31ec9951ebd9112abf308ab9d068ed102e3df01d5b9698d32e91cd5260a9544001901d4012086010200001ff302000a9726e9098601ea87ab94d0834e82b986f08149d798a1cce545bd8c9c90d318c7ddb5eef71794aededaf10ede9eb9f5e106d9b0e092cf04f4dfbdfccb029de5cadbc501abbcf9d0c354d98dd6db28e9f8b1d3178cd597d308959889f707d9c787f102b6a0a88771000701d10193b1d154ced0df3e86bb9b1c9a9af510f6909308adf3ab0483dfa302a3e5a367938761a1e11ecf971ebd9112afc108acef068feb02e4a501d5e3698d32f31cd5260a9743001a01d101f201020000000a9b26ed098601eae3a7aecfd74ea18d8fc59d49f49292fbf145d8b2d5b1e718d1b0dbd3fb179dbbc790cd0ee483d0cbfd06dc81d396f304f6d6c5c3ff029ed5f187d101ac80aa9e9754fab1c9cf28f9fdeee71795defce70898b2e2fb07dccaa9cd02b79a9ccb6d000601d101badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708b197df0485a9f702a4d7f767bbcb61c7fd1edb9b1ebd9112b6dd08b09306929f02e5b101d6b7698d33871cd5260a9b44001901d1011f01000703a201a726f9098601ecf79bfcced34efd89a9c4f14acaffe7899546aaa68195a318eeaacd838717b8e280b1e10ef5b394ced130000701d101fcbbdc9a9b02a1a6e48bf501adcabc879355de9da2ab29aa8ea6a317b0fcaca308a282ee8707e5d48ee102ba87fa972f000701d101b7fcc103000501d101e7feeb1cc6c5a51190dce308bb84fb048a89f302a7aff368b59762bad11effa71ebd9112ccb108b9ff068c9d02e8d52f000601d101c31cd5260aa706001a01d101dd01000601d101a926fb098601eda59a89cebd4f8cb3adefbf4ad9bcdfe0db46b7f99de5ed18f3949ff5c917bda8b4cccf0ef8a5dff9df30000601d10104fdb79ffdf502a1def7a1fb01adec94adfd55eeef9be529b29184ed17b5c19eed08a3d09ac907e795dfcf02bac4f4b930000601d101bcdcc5ef7ce6cef33ef497a51ccc8acb119486ad08bcd795048aef9d02a7e99d68c9b962cddf1f85a91ebd9112cfff08bbd1068c9d02e99b38000601d101cd1cd5260aa906001a01d101cb01010000000aaf2781098601eeaf94b0cdfb4fbab1baefa94b84f3c9e7ad46e0f2f3d7cb1981d198cd8f17cafbd19d990f80fdc1fb8909f0cbe5bba30580a9eba98302a387b0e48d01aed19da2bb56a0e5889329ca99a0cb17c38ff6cb08a8b8a08f07ebdad29902bbfbe39f02b4e9b9a101bdcaa1f97ce6cef33f98e0d31cdcdabd119e838b08c1cde3048d9f9b02a9959b69869f6387891f97af1ebd9112dae908c0c7068c9d02eaed01d4e5698d33eb1cd5260aaf0a9109c70983038101e701a5694d372321150f0b07050301131e97010100001c91020100001be9020e060202150208271a0e04030201180c0c0112051be70208020204021602090c03431f0a0a020110051be5020500001bc10207080a18070b1e140111240a0902010110051bbd020300001b8d02130b0501080d0317011815031f100116020112051b8b020404062119121e04120101250502020310051b87020500001aa10209030101010118410661460b0b04120710051a9f020302f4002b0101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block49 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1299,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block15 (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1223component_11Block31 (.cons rankEight1155Head1223component_11Block30 (.nil))))))
      23 1796 0x1fcd02000a9726ed098601ddb191e7bfd949e5dba2bff345d8c2eac9df41c1d9f0f0b5179dc0f8edf515eb9dfafae70df88daef59306aafab89dfd04d2d9e4fcb1028ea8e889ff01a298beb9994feec8ffed26cefccac915e3fcd1b507dccc8ef507a5d0aea902b79ae4e302a4c6c4e101badcefd575000501d4019efac71ca5ac8910fce79f08adf3ab0485aaef02a3e5a367bbe361a1e11ecf971ec99512afc108acef068feb02e4a501d5e3698d32f31cd5260a973b001a01d401cc010200001fa702000a9b26f1098601de8890cb84954a82daeeac8745f3f487a5c341dbb8fa958117a6d1ad8cc115f3e8a8dcab0dfdcab4d4a706adb98ca6a904d4c3bc9c8d028f93848ce301a2d89c87d5508df9ecd926de92efc515ecc4928107dfd0c9c107a8bf9ca502b89589b702a5b9befd01bba69fa175d798953eb7b58b1cb0bb851183bd8308b197df0486f69302a4d7f767e4b761c7fd1edb9b1ec99512b6dd08b09306929f02e5b101d6b7698d33871cd5260a9b01ba001901d1011fa602000603a501a726fd098601e08d8cf5d1c94ad9d9d1f0c346c687ddb8ef42a8d69682e517c282c9e8a5168dc7b280f70e8e81c5f1e330000801d40180c1fba10291d1d8958f01a497b4f38950ec8cb39d278bd5deb916869ad3e507e8ddf9a507b18be69902bb83f7b302a892add101bd82ae8538000501d40180e4d71cd1e7f91197beaf08bb84fb048bd7ff02a7aff368deb362bad11effa71ec99512ccb108b9ff068ed102e8d52f000601d401c31cd5260aa706001a01d401b9010100001ea902000aa926ff098601e0b8cca7b3e74ae899b7e6cd46d3e0abe6e142b5c5dad58b17c6cae3f7cb1691ecc8f1d90e90e088e1ad3a000701d101daf5adcb8f029286e696c101a4b7a3daa750fbe4e9d32793a0f0f7168abeb48b07eaa096cb07b2c39d9702bbc189dd02a8cbeadf01bda785eb39000501d1018d81f91cd7afb7119ae9a108bcd795048cbdd102a7e99d68f2dd62cddf1f85a91ec99512cfff08bbd1068ed102e99b2f000601d101cd1cd5260aa906001901d1011ea802000603a501af2785098601e1bb8abcdac14b93d8e9c8eb46fcea96f0b742dc94a8cbfd17d4a3b2a5bd169edc8dc3ff0e98fbd1b08b30000701d401ddd3f0bad90293a6909ad701a596f0908151aaee8cf527aa82a8b11697a9d4fd07eee6eebd07b6e9c29102bcf8c0db02a9f8a28901be958d9d7d97f0ff3fb1d9df1ce885f111a4e9f708c1cde3048eeec702a9959b69afdb6387891f97af1ec99512dae908c0c7068ed102eaed01d5b9698d33eb1cd5260aaf79001901d4011df502000503a501f502000ad127a7098601e79ec08ae0bf4d8a95aea09548e5cccafcc944b6fcb7c38318a1eeeea9c316e7d492c1810ec7c2c298f534000701d101ed969688a7029aacfeb2a901a9b4cbeaff53b5cdaa8b28aaffe2cf16e089ba830888cce0c307cf97e8ef02c587f8a502b1c9b0f701c384e1e339000501d10181cba11dc6c58f11ddc38908ddc39d049caeb902b0e3e56c89a565cbf71ffdd11ec9951398970ca8c306b2dd02f49301dfa56fe735951cd5260ad13b001a01d101f401000603a501d727ad098601e8a0fea087994db5d4e082b3498ed6b6869f44ddcb85b9f518afc7bcd7b516f4c3d793a70ecfde8ae7d330000701d401eff4d8f7f1029bcca8b6bf01aa9498a0d953e4d6cdad28c1e19a8916ecf4daf5088d93b8b507d3be8de902c6bfafa302b2f5e8a101c3f2e99539000501d401a6a3871dd79bc911e7c3df08e2b9eb049edfaf02b28fe36cc6a36685a1208fd71ec99513a38126000701d401f5e502000601d401b31cd5260ad706001a01d401cb010100001ba502000add27b3098601e9a3bcb5adf34de19491e4d149b7e0a18ff5458499d3b0e718bda08b85a71781b39be5cd0ed7f9d3b6b13a000701d101f2d39be7bb029cebd2bad501aaf3e4d6b35493dff0cf28d8c2d1c316f9dffbe70891da90a707d7e4b2e302c7f6e6a102b4a29fcb01c4e0f0c739000501d101cafaed1de7f28311f1c4b508e7b0b904a190a502b3bbe16d83a166becb20a1dd1ec99513adeb26000701d101f7b702000601d101d11cd5260add06001901d1011ba401020000000ae527bb098601ead1b9fcb6eb4e9b93a9bcf949eec2dac7bd45b7d7e5f9ff18cfc0f3c2bf1792c7f7a8d50ee2f3def4d909ac8f98cdb904f6a6caa6f3029ec08ac09d01abf39ff3ab54d2c1caa728f6ef9bbb178aeefcff0897e385bf07ddc28edb02c9ebafc902b688948301c5f3cfdf7d97f0ff41fbeff51dfe8ffb11feeffd08edf9a104a4a6ed02b5a1896dd4c9678b8320b9e51ec99513bca30ca8c3068ed102f9cf01d5b96fe735f91cd5260ae50a9509c70983038101e701a5694d372321150f0b07050301131af1010100001a870205030202160218121707151704020f0810051a83020e040802020a090433180a0e16020909060112051a810205028700310101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,1,true⟩],1861,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2180 0xec52b91098613e0c68fd9e708fdabc1a8e906caecdac8cd02ff8ec0b8a301e5ef8d889578b48cf88b36ddc0888520eba6b8830af98ce8810aab99a4e509e5c09ae903b988b6f703a1eadea301bd83ceb371fa99db3bd8b2855a000501dc01a3df8d03000d01dc0192d1f760af8d2bddc51eab8b12def90bf6cd12000801dc018b01000801dc01c501001a01dc01c701010000040505012505061e0c181e020a050114000508ec01012528110203012e030c07060c0d000b08dc01cb2b97098613e8d9cddcc9098185e992e706cdc8c4c9c30380accddbcd01e6cdfbb6fb78e5e59ce536f48b8d8b20f8ed87ed0afdcf82cf0aafbbacab09e9c5c0e703babeb9b903a39795cd01bdd1cfbd72a99d9554000901af01aabb8303000e01af018eb960af8d2befcb1eab8b12e6d70bfb100008078001dae502000601af01210ecb03001a01af01bf0101000010bb02000ecf2b9b09860983c283d9bb06cfb0b5f4e7038196819de901e78d9aabbf7986f5b5a1378392bb8f2181f1bd890b80d0bf830ab2a7b1af09ec9eafbb03bbb7e5e503a48a8fe901be85d09972c8ca9158000901ac01aef8a703000e01ac01b6e560af8d2bfbcf1eab8b12ebeb0bfee711000801ac01a101000801ac01cf01001a01ac01ba01000608da01d12b9d09860984e090fce506d0a4aecab90381cadafef701e7ace9e5e17997bdc1bf378ad692912186b3d7d70b82919d9d0ab3ddb3f109edcae6e503bbf4bbfb03a4c3ccf701be9fd0c772d8a0cf4e000901c701b196f903000e01c701cafb60af8d2c81d11eab8b12eeb50c80b911000801c701bf01000801c701d101001a01c701b7010100000502010111061009150354230112231415000804b50110b302000ed52ba1098609879cabc3b906d28c9ff5dd0382b48ec19301e7ec88daa579b8cdd9fb3799ddc095218fb88cf30b8592d9d10ab6c9b8f509f0a3d5b903bcede8a703a5b6c79301bed3d1a372f7cdcb53000901af01b5d49d03000d01af0193f3a760af8d2c8dd51eab8b12f3c90c83dd12000701af01dbfb02000801af01d501001a01af01b201000501af01b102000ed72ba309860988bab8e6e306d38098cbaf0382e8e8a2a101e88bd894c779c995e69937a1a197972193faa7c10b86d3b7eb0ab7ffbbb709f1d08ce303bdaabebd03a5f084a101beedd1d17387a48952000901af01b7f2ef03000e01af0187bd60af8d2c93d71eab8b12f6930c85af11000701af01dc9902000801af01d701001a01af01b00102000010a502000ee12bad0986098ed0fb97b506d7c3f3f7c90384f0a987e701e9a9e5b7f17a9bfea3af37c6f3caa121aac5acc70b8e978eed0abf8dc88109f8aea1b503bfd9edab03a88fb5e701bfefd3b773d5d4bf58000901d601c38c8903000d01d60194ecab60af8d2cb1e11eab8b1383850f000a01d601ddaf02000801d601e101001a01d601a401020000191716036f050310081b14030c0000000101010505290205111a181d070507011026000a0ab5010eed2bb90986099685caebb106dcfbc7f9b50387acc3cebb01eae7c295bd7affaeece337f489d4ad21c5d2cc9b0b979bc4890ac7d1d78d0a80b8edb103c2c5f2af03aae8a4bb01c18bd5cb74b3dbb34f000901b301d0c3f503000d01b30195e5af60af8d2cd5ed1eab8b1392c10f000a01b301dee302000801b301ed01001a01b301950101000001070081108f02000ef32bbf09860999dff2d5af06dfd7b1faab0388cad0f1e501ebc6b0c4a37bb18791bd388ad4d9b321d3999c850b9bddded70acbf3ded30a84be93af03c3fbf4f103ac94dbe501c1d9d6d574e2deed5c000901ac01d79feb03000e01ac01a1f160af8d2ce7f31eab8b139a9f0e000a01ac01dfbd02000801ac01f301001a01ac018e01000507cf010ef92bc50986099dba9abfad06e2b39bfba10389e8de958f01eca59ef3897be2dfb69738a19fdeb921e0dfebef0ba09ff9a50ad095e6990a88c3b9ad03c5b1f7b303adc1938f01c2a7d7df7591e2a74f000901a601ddfbe108a4868f07000901a60196deb360af8d2cf9f91eab8b13a1fd0ca8c312000701a601e09702000601a601200ef903001901a601108702000601a6018b2bd7098606eac6d9fe83038dc385ff8d01eec1e9ffbb7cf7e8a4a538e580edcb2289b3dbad0bade6c98f0adcfbfceb30000601a601c9d3fef904000701a60191dafd769eecd507000901a601f28fc308a98bcf07000a01a60193f960af8d2db08b1eab8b13b9970989cf11001101a6018b01001a01a601f301000601a6018d2bd9098606ebbad2d3d5038df7dfe09b01eee1b9b9dd7d88b0b0c338ecc4c4cd228df5f5fb0bafa7a7a90adeb1ffad30000601a001ca90d58f04000601a001c4abdbab76aec39308000801a00110f4ae9508aa98e908000901a00198a88f60af8d2db68d1eab8b13bbe1098ae912000f01a0011f0f8d03001a01a001f101000601a0019d2be9098603919dade98b01f0deb58bed7e8cf192b339a8e1fcdd22b287caeb0bbbad98f90ae9e293bd2a000601a001cdf686bf04000601a001c5fbde9b5cb19af308000901a00186a3a508b382b907000a01a001c9bf60af8d2de69d1eab8b13d0b10994b911001101a0019d01001a01a001df01010000000f9f2beb09860391d287ca9901f0fe84c68f7e9db99ed139b0a5d3df22b6c9e5b90bbcedf7930aeb9895ff310006019701ceb2dcd5040006019701c695dec95cbdac9108000901970188c1f708b48fd307000901970199ddd560af8d2dec9f1eab8b13d2fb0995d312000f0197011e0f9f03001a019701dd010100000fc702000fb52c8109867fd3d2a59b3a838e90f522e8a28a930bcdb683b10afaeab1d506e5c982a703d3ce90c702a1edd68d01c8b3e2c35dc2e9db39fcaae91aacf0c711a192fd08c0a0f103e1ebc102a18da7019bbbc760af8d2eaeb51eab8b13efa909a2f10688cf02e18101d3e76ef932b71ea11c0fb50a8b09c70983038101e701a5694d372321150f0b07050301130fc60102019a00330101000100
      (by decide) ⟨930, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block50 (.nil))
      26 1801 0xdd92aa509861f81d780988512cde7b3a88308bad1f4b58d0699f7e6b88102e8f0d1bcaf01d8c3cabde971b5d7e3b733c6f9ad991ef7af9b8f0aa7e5898509deb49cf9099ce0ef8d039fbc89d30389cafaaf01b287baff71a7d48b3bad93d560000501e00197f9dd03000e01e00190d360af8d2998d908000701e0019e8102001101e001d901001a01e001e70101000073050425070513130203171911080e0000006c241818180c0c100d1102010c24000b01de01df2aab09861f8fa2929cd312d5faf1aae508beac9c9f8b069cd3d0b8f702ea8ededfd901d9a2b8eccf71e7b0889133ddc4b29f1f84f5eaf90aaca7a3d309e2d6a4bf09a0e6958b03a0f28c95038af7b1d901b2d5bc8971d9a69d3bc794835e000501d8019f85bb03000d01d8018acd9560af8d29aadf09000701d801a2f702000f01d801220ddf03001a01d801dd0101000012034c05141c030b09020a000000110c02041107011611061a0143060e22000b04c801f12abd098612eeb5abb38b08c9bb93dd8506a4e78ebbd902ede986c9d701dbbf83f98172fcb8f69f34a1a5c1b11fadc9dab70ab9edf3bd09efbcbb9109acf6878503a59493db038efcd7d701b4bfbfa772ee9cd354000901b501b4a8d503000e01b50182db60af8d29e0f108000701b501b1d902001101b501f101001a01b501bf0101000011b702000df72ac3098612f6c8e9b5ed08cd95bbc78306a7c2f8bccf02ef8793ed8101dc9df2a7e773ae919af934b7f0c6b71fbb90aaa10abeb08e8b09f3dec2d709b0fbad8303a6ca969d0390a98f8101b58dc0b1739feee55e000901b501bbb4b303000e01b501bf9d60af8d29f2f708000701b501b6cf02001101b501f701001a01b501b601000504dc01b102000dfb2ac7098612fc80bdb7d908cfd1d68dd706a9aae9e7f302eff0c7af9d01dcdd919cab73cfa1b3b534c6f7f4bb1fc494dfbd0ac1b1cabf09f6cac7db09b3d49bd703a7c3c2c903919c899d01b5c1c18d73c0faf158000901de01c091c703000e01de01e7c960af8d29fefb08000701de01b9f302001101de01fb01001a01de01b001020000060d02020d0c05063c310c0d0c000000060302010e0a0f06031830410718180314021228000a07c1010dfd2ac9098612fedca7b8cf08d0efe3b18106aa9ee2bdc502f0a5a190ab01dcfce0d6cd73dfe9bfd334cebbcbbd1fc8d6fa8b0ac2f2a8d909f880ca9d09b580d38103a88098df0391d5c6ab01b5dbc1bb73d1c0f755000901c901c2c09103000d01c9018cfbdf60af8d2a84fd09000701c901bbc502001001c9010dfd02001a01c901ad0101000022182c04180e07080b0601020c12000705f901119b02000e892ad50986138f83a3be9308d8a4b384fd06afd6b6bfb102f2e1bbd6ff01debabdb49974c39a898734fbd1d5c91fe3e499df0acbf6ddf50a80c4d9a909bd8b9efd03aaec9de30394aeb4ff01b6f7c3cf74b4e59b39fcaae95d000501b501d0d7cd03000d01b5018df4e360af8d2aa9891eab8b1299ed0bc5b10688cf02e18101d3e71b000801b5018901001a01b5019a01020000118d02000e932adf0986139cceb5c2e108debaf5b5cf06b49a91ebcb02f4e8fcbcc501dfd8cad7c3759682c69d35a1a488d31ffaaf9ee50ad3bab4f70a87d2e5f309c3e9b3cf03ad9bccd10396cde6c501b7f9c5b57587c3b93a8b8ed362000501b501dcc0bf03000d01b5018ed9d160af8d2ac7931eab8b129ebf0bcdcb068a9502e18101d49d1b000801b5019301001901b501118c0102000010fb02000e9f2aeb098613acf5b1c8a508e5efc589cb06b9d1e5edb702f7a597839901e196a7b58f75f9b38fd135ceba92df2095bcbeb90adcbeea930a9096f4ff09cbf3ffcb03b087d1d50399a6d59901b995c7c975eae7dd3abcb0df63000501b201ead7fb03000d01b2018fd2d560af8d2aeb9f1eab8b12adfb0bd7b7068fa902e18101d5d11b000801b2019f01001a01b201fa01020000000ea72af3098613b7e4d9cbfd08eae7fa96f306bda1c8c3ff02f8f7fe87d101e294e59e9776bbd3c0c935ecc8eee720a7c5a8f10ae2c1e2fb0a95eeff8709d1a5dcf303b1faaaad039b8cc9d101b9fdc98176acfff53add9ce71aacf0c710f492a367000d01dc0190a3ad60af8d2b83a71eab8b12b8a30ca8c30692e102e18101d6c91b000801dc01a701001a01dc01ef01010000231d14111c01013004090a0101010e000000090b03011819230b3212010301020e26000a01b9010eb72b83098613cdc3a9d3ad08f4d8e4b1c306c4c18df18f02fc9dcc90c101e491e0f0a777c094a2b936a8e6a6f720cbd6fde10aeec7d4cb0aa19f939709dc8997c303b5dfdbdd039ed8b2c101bbcdcbf177b1b0a53b9ef4f71aacf0c7118786f308a4868f03e1ebc102a18da70191c4dd60af8d2bb3b71eab8b12ccf30ca8c30699d102e18101d8b96ef932b71ea1210eb70a8b09c70983038101e701a5694d372321150f0b070503011310d9010101af002d0101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block51 (.nil))
      24 2094 0x13a102000cf929c509861da8a4dfcea511cbafd2fbe307ffacf795ad05eebac6a9a102d58efd878f01ccd5e4d1896b9ad3989730ddc8dcb91d9ec59def09dfc1dfa5099a93a49908dc8c8fad0388dbe1b302f484858f01df9c83896b8db1eb39fcaae91ff1dbef67001101b50182c8b3569bd526f7f917aeaf0c000701b501ab9902000b01b501f901001a01b501a001020000000cff29cb09861db5eff1d2f311d3c390fec50883879effab05f196b0aa9702d6ad8aaab901cdb4d2ffef6bccabbcf130f493e1bf1dac8bedd909e483f9f3099eb5abdf08e091b5ab038a91e3f502f5b0bcb901e083bdef6bbf83fd61000501b80180bfd903001201b80184f5569bd52789ff17b9990b000701b801acdf02000a01b8010cff02001a01b8019301010000138b02000d8329cf09861dbef7a8aba711d8fae580b10885c3b9c5ff05f2fea1d5bb02d796bdecd501cdf3f1f4b36bedbbd5ad31839b8fc31db590a2f509e785b6a709a1a1b0e308e2eaa3ff038b8b90a102f6a3b6d501e0c8bab36be0908964000501b8018aacf503001201b801ada1569bd527968317c0b50b000701b801ade302000b01b8018301001a01b8018a01020000138702000d8529d109861dc3bb83d7c111dbd6cf81a70886e1c6e9a905f3f29aab8d02d7cb97cde301ce93c1aed56bfe83e1cb318adee6c51db9d2bdc309e8c694c109a2d7b3a508e496dba9038bc7e6b702f6dcf3e301e0eaf8d56bf0d68f64000501dd018fa3c303001101dd0183c1b7569bd5279c8517c4830ca8c30688cf03aea515000901e001210d8503001901e0011386010200000b0310370b132b04060d06010c000000190807091602061e0b01181b14020e25000b03cc019d29e909861df9e7cbe9f911fca4c78caf0895cae691a105fee1c2aee502dcc3ccdb8b01d18efae9ed6dc4e4f4b331e58afadd1defecfceb09facefef909b3dfd1bd08f4abf3a103919ff0bf02fc8ed18b01e488e3ed6db79ed75a000501e801cab2eb03001201e801b3bf60af8d27e49d08000701e801ece502001101e8019d01001a01e801d501000506e40119060d0d10772b06020a0d0c0000000f080d0a02031518100701110718120105011222000501010706ba0100000da129ed09861e82ef82c2ad1281dc9b8e9b08988780d7f50680c9b3da8902ddad809da701d1ce99deb16de5f58cef31f492a8e11df8f1b28709fdd0bbad09b6cbd6c108f784e1f50392999ceb02fd81cba701e4cde0b16dd8aae35d000501e401d4a08703001201e401dbeb60af8d27f0a108000701e401f08902001101e401a101001a01e401cd010100004e1230110101040117011802030b020105011200000003151803450313021d01110227000c01e001a329ef09861e87b2ddeec71284b8858f910899a58dfb9f0681bdacafdb02dde1d9feb501d1ede998d36df6bd998d31fbd5ffe31dfdb3ccd509ff9199c709b881d98308f8b1999f0392d5f38102fdbb88b501e4f09ed36de8f0e939fcaae920d996d562001101e00185f08160af8d27f6a309000701e001f1db02001101e001a301001a01e001c9010100000a480b0304061615050303030f010e000000050301151c06271a190c04090c24000a08db010dad29f909861e9e85a6cbc91292839793df089fbbd0abf106868187dbf502dfe99ae3fb01d38bf6bbfd6ec9a5d6a332a1a8b2ed1e93fed1db0a86d4f0c909bf8fe5cd08ff8fadf1039585a1ef02ffdab9fb01adf580bb6ebbcf8739fcaae95f000501b801e7dd9103000d01b80186d4ef60af8d2894ad09000601b8010af9f503001101b801ad01001a01b801b501000602f401b92a8509861eb99bcad4e512a2aa9399a308a6f09fffed068bb8dbdde102e2a5b5aacf01d4c9d399c96facd69fd732cebebcf91eaf8bf1af0a8fd9a5e509c7d3f4d9098799f9ed0397f1a6f30382b3a8cf01aee7b59f6f9ef3ab3aa2bcb55e000501bc01f290bd03000e01bc01cdf360af8d28b8b908000701bc0183e102001101bc01b901001a01bc019f0101000001070081000dbb2a8709861ebddfa680ff12a585fd9a9908a88eada397068cacd4b3b302e2da8f8bdd01d4e9a2d3eb6fbd9eabf532d68293fb1eb3ce8bfd0a919a83ff09c989f79b0988c6b1970398adfd890382ece5dd01af81b5cd6fafb9b13aab91ef1aacf0c70ff4bf8771000d01b80187e28960af8d28bebb09000701b80185b302001101b801bb01001a01b8019b01000601b801c52a9109861ed4b1eede8112b2d18f9ee708aea4efd3e90690f0afdfcd02e4e1cff1a301d687aff795709086e98b32fbd4c7851eca9991830a98dddb8109d09883e5098fa4c5e9039addabf703858c97a301b083b7b3708297cf3ad6bd915e000501b80180a7f903000d01b80188c6f760af8d28dcc509000701b8018dcd02001101b801c501001901b801128902000601b801cd2a9909861ee6c0dc8ee912bdc0b7a2bf08b39da4e1910694c092b69502e6b4b6f5db01d785ede09d70d2a79a833399e3a38d1edca1fbbb0a9ee0d3e909d5f08ded0994d6a391039cd084cf0386f28bdb01b0ebb8eb70c4afe73af992f95e000501b80189e2a103000e01b80197cf60af8d28f4cd08000701b801949502001101b801cd01001a01b801fb01000501b8010dd32a9f09861ef48bee93b712c5d3f5a5a108b6f7cccb8f06979bfcb78b02e7d2c4998501d7e4dc8f837183ffbedd33b0aea8931ee9e8cba50aa3a2eeb709da9295b30998dbc98f039e86879103889ec38501b1b9b9f570f681f93b9393a71aacf0c71090edff08a4868f03e1ebc102a18da70189d49160af8d2986d31eab8b1299ed0b998b0688cf02e18101d3e76ef932b71ea1220dd30a8b09c70983038101e701a5694d372321150f0b070503011311f1010101b5002d0101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block52 (.nil))
      26 2199 0x158702000c9f28eb09861bdcbdd1899310d18bb0d2a50bf0e3c7a8bf07c7e2a1dfcb05c5d9909bb702c2cbb5f59901c1c6ed938f65b1a6f1d12e8ae390df1bd3a1f0b9099be0d09308da94b2ff089fbcd5cb02f3b1bbd502dfe9c79901deeabdb361000901d601e1cb9f03000901d601e9afa903000501d601bcd56ebbdd24e99f1eab8b168bf90e000701d601acbd02000601d6019b1ea1230c9f06001901d601158602000504fb010416021e060c0b13042c020c0b0d000909af01fb02000ca328ef09861be5c587e1c710d6c384d4910bf4d4ba97c307ca9ebca69f05c7c181c6db02c3b4e9b7b501c2868c87d365d2b78a8d2e99eabee31bdca6a5d5099ee28cc708dd80b88308a295c49f02f4aae88102e0dcc1b501dfb3a4e76000090c9a01eccfa303000901e501eaf98502a18da77be5816edfe924f5a31eab8b16939516000701e501adc902000601e501af1ea1230ca306001a01e501fa010200000601035a0504654f12070b010c00000005020222091902571110011a240d0e24000a10bc010cab28f709861bf7d3f592af10e1b2acd7e90bfcb69ff5cb07cf96f1b3c705cb90e49da302c587d0bbed01c384c9f0db6694d7bb852eb7f99aeb1beeaf908d09a4e585af08e2d8c28b08a7c7a1c702f69dc0d902e2c2b5ed01e0c4f3cf6688868161000501c0019da7e703000901c001ee8cbd03000501c001b5d96fa881258dab1eab8b16a1cd0e000701c001afe102000601c001d71ea1230cab06001a01c001e30101000014d902000caf28fb09861c80dbabeae310e6ea80d9d50c80a792e4cf07d1d38bfa9b05ccf8d5c8c702c5f183fe8901c3c3e8e59f66b5e7d3c12ec780c8ef1bf7b3c5a909a7e6c1e308e5c4c78f08aaa0909b02f796ed8502e3b5b08901e18ddb8366000901c001a7e1bb03000901c001efd69902a18da77cde856fcc8d2599af1eab8b16a8e916000701c001b001000607be013deb1ea1230caf07001a01c001d8010005068401b302000cbd298909861ca0b5aba09910f9ece6e08f0c8df2a4e99d07daa5e8f1c105d3a4a2a08502c8e1f8a5eb01c5a194fd8d67a9e0a9932efbdaa9fd1c9782ffcb09b2abd59908efbed8dd08b3d793c102fabfc89f02e6c7dbeb01e38cc4f960000901bd01ccaba103000901bd01f5989b02a18da77deb9f70cab725c3bd1eab8b16c28b16000701bd019bdd02000b01bd01bd01001a01bd01b201000605fe01c1298d09861ca9bce1f8cd10ffa4bae1fb0c91e397d8a107dce283b89505d58c93cba902c9cbabe88701c5e0b3f1d167caf0c1cf2f8ae1d8811ca087b4e709b5ad91cd08f2aadde108b6b0829502fbb8f4cb02e7bad68701e3d5acad5c000901b701d6e4f503000901b701f6e1f703000501b70193cb70eec325cfc11eab8b16c9a70e000701b7019ce102000901b701230cc103001a01b701a701010000000cc7299309861cb787f3fd9b1187b7f8e4dd07e0bcaba29305d7e7fdcc9f02cae9b98bb101c6bfa2a0b767fcc8e6a92fa1acdd871cadce84d109b9efac9b08f6cce5a708bab5a89302fceef78d02e8e78db101e4c2c7bb5d000901d001e6bbb303000a01d00190c102000501d001d08d71a4d525e1c71eab8b16d4910e000801d001a701000b01d001c701001a01d001970101000006100319240c2f011802031003010e14000708f301149302000cc9299509861cbbcbcfa9b5118a93e2e5d307e1dab8c5bd05d8dbf6a1f102cb9e92ecbf01c6def1dad9688d90f2c72fa8f0b4891cb2909f9f09bbb08ab508f882e7e908bbe1dfbd02fdabcda302e9a0cabf01e4e6fb955b000901ba01ebd89d03000901ba01f9f5af02a18da77ee4a371b6db25e7c91eab8b16d7df16000701ba019ee902000b01ba01c901001a01ba019201020000148902000ccd299909861cc4d38681e9118fcbb6e7bf07e496d38c9105dac3e7cd9502cc87c6aedb01c79e90cf9d68aea18b832fb7f7e28d1cbb94d4bb09beb1c6e908faeeeced08bebace9102fea4f9cf02ea93c4db01e5afe2c960000801b70120f691f104000901b701fbbf8b03000501b7018ccf71dae725f3cd1eab8b16defb0e000701b7019fed02000b01b701cd01001901b7011488020006038d01d3299f09861cd29e9886b71197def4eaa107e7f0faf68f05dd9fd1ce8b02cda5d3d28501c7fcfefe8368dff9afdd2fcec2e7931cc8dba4a509c2f3e1b708ff90f4b308c2bff48f02ffdafc9102ebbffc8501e69cfdd756000901d60185e8af03000901d601fdedd503000501d601c9917290f92685d31eab8b16e9e50e000801d601b301000b01d601d301001a01d601f901010000050208240713051701120618061002011016000504b00101070081000013f502000cd529a109861cd6e1f3b2d1119abadeeb9707e98f8899b905de93caa3dd02cddaadb39301c89cceb8a568f0c1bbfb2fd686be951ccd9dbef309c4b4bfd10980c6f6f508c3ecabb9038097d2a702ebf9b99301e6c1b1b17c9cdbe139fcaae9218b85996d000801b70104fed2c302a18da77fdda772a2ff268bd51eab8b16edb317000701b501a1f502000901b501220cd503001a01b501f401000502ed010cdb29a709861ce4ad85b79f11a2ce9cedf907ece9b083b705e0efb4a4d302cef8bad6bd01c8fbbce78b69a299e0d52fecd1c39b1cdae48edd09c8f6da9f0984e8febb08c7f1d1b70381cdd4e902eda5f0bd01db96dd8b699597915b000501b801a7e8dd03001201b80199e9569bd5269ddb16f89d0b000701b801a3bb02000b01b801db01001a01b801e50101000013cf02000ce529b109861cfaffce94a111b099aef2c707f2fff2b48905e5b38fd0ed02d0fffbbc8301ca99ca8ab569f5829deb3092a3f6a51cf1af93e309d0bab1a1098bf78b8508cecfe6890383fd83d702efc5a28301dcc394b569e7f5af39fcaae91fc0b9e30fe7dd9108a4868f03e1ebc102a18da70180fed7569bd526bbe5178aa30ca8c30688cf03a68501d3e76ef932b71ea1210ce50a8b09c70983038101e701a5694d372321150f0b070503011313ce010201bb00330101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block53 (.nil))
      23 1891 0x6f0504041410081716030a0e18190e000a058a01179102000bd1289d09861aabece6cd9d0fe78e8aaeab0ba58a87b3b10797cc9bfde505a2afae8fb903e1d8d7e6bb02b2c489a9f702a18281bdbd01b7f5d2b2e10183afbaedb360abab94bf3da79bbbcb2be593cf911aa38be2d708e183f69d08a2d9d0f107eaf7e7e502e0f39afb02cea7f7f701d3dedcfd78000501cf01ca9eff208abcd1139ff19709c6d09d04cad1e702cdb8e575a9fb6f92f722fed11eab8b14ff9726000701cf01979302000601cf01951ea1270bd106001a01cf01900100050ed3010bd528a109861ab4f49da5d10fecc5deb0970ba8fafaa2b5079a88b6c4b905a4979fbadd03e2fea8e0e702b3adbcec9302a1e5b286f101b8b4f1a7a50183dcd0f7bf60ccbbacfb2bf49afd951aac9097f308e485b2d108a5c5d5f507edd0d6b902e1ecc7a702cf9af29301d4a7c4b17c9cdbe146e2c1bb2095c0d513a6c0b30a8e89ad05a2c9db02ceabb975d2a76fb993238ad51eab8b1586b3019a000701cc01989f02000601cc01a91ea1260bd506001901cc0117810101000016eb02000bdb28a709861ac2bfafaa9f0ff4d99cb2f90baee4a6c8fb079de2deaeb705a6f389bbd303e4f6e298a902b4cbca8fbd02a2fabaf4ff01b993dfd68b60fe93d1d52c8ae6829b1ab9d6e7dd08e8c7cd9f08a9e7ddbb07f1d5fcb702e3a2c9e902d0c7a9bd01d594dfbf60f2949177000501db01a686db03000901db01ceca8d02a18da7768ee969d691239cdb1eab8b15919d16000701db0199f102000501db013ac71ea1250bdb07001a01db01ea01020000220614150318150101230c02021713000c01db01e728b309861addd5d3b3bb10858098b8bd0bbab6ff968707a597ae82b305acaaddbdbf03e8e7d587ad02b787e4d69101bad1bcb3d761e1c49b892cb7fc8ca71ad4e487b108f1cc82bb08b2abecc707f9e0c8b302e68eceed02d3a0989101d6ef95db61d5b8b566000501db01c792e703000901db01d3a7a102a18da77787ed6ac2b523c0e71eab8b15a6f116000701db019d9502000601db01831ea1240be706001a01db010506c501070c060f02081e291305012a06010e0f000a04f0010bf328bf09861af8ebf7bcd71095a794be810bc689d7e39307accbfdd6af05b1e2b1bfab03ecd8c7f6b102b9c3ff9ce501bc8f9991a362c4f4e4bd2ce59296b31aeff1a78508fad0b7d708baeffbd30881eb94af02e8fad3f102d5f986e501d8c9cbf763000901c301e89ef303000901c301d884b503000501c30180f16baed923e4f31eab8b15bcc50e000701c301a0b902000601c301bf1ea1240bf306001901c301169301010000000bfb28c709861b8afae4edbf10a096bcc1d90bcdebbdc19b07b1c4b2e3d705b5b29495f303efa3e9eb8902bb96e6a19d01bd8dd6faab63879595b52d83a0f2bb1b81fa91bd0980d3b0bf08c0c885db08879cf1d702eaedacc902d7defb9d01d9db9adf6a000801c00120fea6fb04000901c001db97ed02a18da778d1c96bf6f123fcfb1eab8b15cafd16000701c001a2d102000501c0013be71ea1240bfb07001a01c001f701000503a701d102000c8728d309861ba69188f6db10b0bdb8c79d0bd9be968ea707b8f982b7d305bae9e897df02bdd380e7f101becbb3d7f763eac5dee92db0b6fcc71b9d87b1910989d7e5db08c98c94e7088fa7bdd302edd9b1cd02dab7e9f101dbb5d0fb60000901e7019fb38703000901e701dff58102a18da779cacd6ce39524a1871eab8b15e0d116000701e701a5f502000601e701a31ea1230c8706001a01e701d00102000038020b01140617010f01201818031514000503a7010b0f010b100b0d2f400603010c0d000a04dc010c8d28d909861bb3dc9afba910b8d0f6c9ff0bdfa7c2b4ed07bcd3aaa1d105bdc5d298d502bef18e8b9b01bfaaa286dd649c9e83c32dc78281cd1baace80fb098e9a80a908cdae9cad0893ace3d102ef8fb48f02dbe4a19b01dca2ec895d000901c001aff98d03000901c001e2a3cb03000501c001878f6d99a724b38d1eab8b15ebbb0e000701c001a7c702000601c001c11ea1230c8d06001a01c001bd0101000015b102000c9128dd09861bbce3d1d3dd10be88cacbeb0be398b5a3f107bf8fc4e8a505bfadc3c3f902bfdac1cdb701bfe9c0fba164bdae9bff2dd689afd11bb3d2b69709919bbcdd08d09aa1b1089685d2a502f088e0bb02dcd79bb701dcebd3bd66000901d801bafd9103000901d801e3eda703000501d801afbb6dbdb324bf911eab8b15f2d70e000701d801a8d302000601d801d51ea1230c9106001a01d801b0010200001e03032a01051105150203042c0216011016000701c501159f02000c9728e309861bcaaee3d8ab10c69c88cecd0be981e1cab707c2e9ecd2a305c289adc4ef02c0f8cef0e101c0c8afaa8764ef86c0d92decd4b4d71bc19986810995ddd7ab08d4bca8f7089a8af8a302f1bee2fd02de83d2e101ddd8eecb7c9cdbe139fcaae921cbc3970fe7dd9108a4868f04e69bf102a18da77aebfd6df3c524d1971eab8b15fdc10ca8c30688cf03aaa501d3e76ef93cf31ea1230c970a8b09c70983038101e701a5694d372321150f0b0705030113159e010201be00270101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block54 (.nil))
      28 3570 0x1000601d8011996b2a09ac30f8db7e08ff50ae583a08baf06eeeae5effb18000601c00103ccabe083e506000601ba0102949aa082a306000601b4017dc68ec6ed05000501af013acbb1bad505006501aa01270b8f03001a03aa01bd010ce5024bc396e0cfc90b8f27db09860584bda085a702a4f8f7a5a901afe294afff5c88e080e129ecda97cf198e82f4c908afabd1c307f3e2fdef07bebdc5fb02d1a0ffa502bfbf97a901caadb2e350000503aa01b9e6a11ed4ba8f12b2d6890990b7c304b0d1b902bed4fb7090a56a9ca921b88f1eab8b148889260007028001858d020006028001cb1ea11f0b8f06001a03aa01de0103000019a90200090006028201199fb9d6f2f70f92efb491e10ae8f492fab306f1a780b6cf18000601ea0103cdd1b0fe9106000601e4010294fdd0cbd706000601de017df3a4d0f905000501d9013ae0bbe1c105001901d4010506aa010a01cf010506aa010501ca0101c09e8ac30500060cca0190f980b50189a7e2f97c9cdbe15c9ebab957b0cacd4f86d1d519003901aa01300b9303001a038001a8010cd5024bdead84d8e50b9327df09860586a591b0cb02a5e2aae7c501b0a1b3a4c35ca9f0999d29fbe1c5d3199787a9e508b2ad8df707f6cf82f307c196b4cf02d29aabd102c0b291c501caf69a9750000501d601d288dd1edfbe9312b9a5a50993dbf704b29b9502bfc7cf70b8d16ac2c521c4931eab8b148fa526000801d6019901000601d601df1ea11f0b9306001a038001d40100050380019f020003000601d80119a3fdb29f910f95cb9e92d70aeaecccb1f506f2c58dd9f918000601c00103cea499bba706000601ba010295afa8f0b106000601b4017e89efd5ff05000501af013aeb80f4f705006501aa01270b9503001a038a019e010cd3024bebf896ddb30b9527e109860587998a869d02a69784c8d301b0c182dee55cbab8a5bb2a83a59cd5199bc9c4b308b3edec9107f88585b507c2c2ebf902d2d781e702c0ebced301cb9acdf150000501e001de99fb1ee5809512bcccf30995ae9104b3808302c080f970cce76ad5d321ca951eab8b1492f326000701e00186df02000601e001e91ea11f0b9506001a038a01cf01040000198b020009000601e20119ad84e8f7c50f9b82f294c30aeeddbfa0f906f581a8a0cd18000601ca0103cfc9eab5d306000601c401029692d9b9e506000601be017eb785e08b05000501b9013b808b9be305001901b4010506a0010a01af010506a0014201aa012901001b01aa01198a010cc7024c878ebae6cf0b9927e50986058980fbb1c102a780b88aef01b180a1d3a95cdbc8bdf72a92accad919a4cdf9cf08b6efa8c507faf18ab907c59bdacd02d3d0ae9302c1dec8ef01cbe3b5a57c9cdbe143f6bcb71ef0849912c39c8f0998d2c504b4c9df02c0f3cd70f5936afbef21d6991eab8b149a8f7c000701ec0187eb02000501ec0137fd1ea11f0b9907001a039601c5010400001b0314030118121902240f0315010e1400080cca01ed020003000601d80119bacffafc930fa396b097a50af4c6ebc7bf06f8dbd08acb18000601c00103d1c2a3ed9506000601ba010297a7e2a7f306000601b4017efae6ef9d05000501af013b9fdad68505006501aa01270b9f03001a039e01ec010cbd024cafeff0f4b90b9f27eb0986058bdce5b2b702a89ec5ae9901b1df90828f5d8da0e2d12aa8f7cfdf19b294c9b908bbb1c39307ff9391ff07c9a180cb02d586b0d502c38b809901ccd0d0b350000501f4019af0911f80ca9f12cd92f9099dc99304b6f8a902c29fcb71b1d56bb59921e89f1eab8b14a4f926000701f40189bd02000601f4019b1ea11f0b9f06001a03ab01b60104000018c7020009000602830119ccdee8acfb0fae85d89afd0afca8d1a5c706fdd48597f318000601eb0103d48dc5e1ed06000601e5010298eec3badb06000601df017fd59383b505000501da013bc9efa3dd05001901d5010506aa010a01d0010506aa010501cb0101c2f6f99705000609cb0192fd8481018b9e8db509003d01b7012d0ba703001a038b01c6010504071c010a0804060202081b110e054ce69cb986f10ba727f30986058facc888ff02a9f1acb2d101b2ddcdeb975dcfc193c92ac786abe719c49db3f108c1b4bbfb0884eb9c8707ced2ddf302d6f989ad02c4f0f4d101cde29f9b5d000501d401cbb5891f96d2a712dab1b109a491fb04ba8be102c484f37282ad6c81d12280a71eab8b14b3b126000701d4018bd502000601d401c31ea11f0ba706001a02fe01a3010400000006000601d90119d5e69f85af0fb3bdac9ce90b8099c494cb0780909fdec718000601c10103d5b396dc9906000601bb010299d1f4848f06000601b501018082a98dc106000501af013bdef9cac905006501aa01270bab03001a038b01b3010c9f024d81b2dd908d0bab27f70986059194b9b4a302aadadff4ed01b39cecdfdb5df0d1ac852ad68dd9eb19cda1e98d08c4b5f8af0887d7a18b07d1abccc702d7f2b5d902c5e3eeed01ceab86cf50000501e101e3d7c51fa1d6ab12e180cd09a7b6af04bbd5bd02c4f7c772aad96ca7ed228cab1eab8b14bacd26000701e1018ce102000601e101d71ea11f0bab06001a038501990103000018ab020009000601e30119daa9fab1c90fb699969ddf0b8291fdcc8d0781aead81f1059288b289f503d685ff99af24000601bf01029a83cca8e906000601b901018098f492c706000501b3013be9beddff05001901ae010503a1010a01a9010503a1014201a401290bad03001a03c901aa010c97024d8efdef94db0bad27f9098602ab8fb9d5fb01b3bcbc99fd5e8199b8a32addd1b0ed19d1e483db08c5f6d6c908898da3cd07d2d883f102d8af8bef02c69dabfb01cecfbaa97c9cdbe144efe8e31fa798ad12e4a89b09a988c904bcbaab02c5b0f172beef6cbafb2292ad1eab8b14be9b75000702a5018da702000602a501e11ea11e0bad06001a03da019501040000010101120713040114025c1c1a090f0210071218000903dc01188f0200040006029c0119e7f58cb6970fbeacd4a0c10b87fba9f2d3078588d4ebef0594e49c8aeb03d7feb8d0f124000601f801029b98d596f706000601f2010180dcd5a1d906000501ec013c898e98a105001901e7010506d1010a01e2010509c0010501dd0101c4c5eee305000609c00194998695018cb1f3d97c9cdbe15ea79b9959abb2ad4f86d1d545949cbd41c1faa139fcaae925003501b5013201001b01b501188e0107040423030d05040710040506070801010112054db7dfa5a2c50bb327ff098602acadc6f9a501b49baac8e35eb2f1dcfd2af49cb5f319dfaad3c508cab8f197088dafab9307d6dda9ef02d9e58eb102c7c9e3a501cfbcd5b75c000501f501949cbd1fb7deb312ee9f8509adff9704bee8f502c6dcef72fbb16cf4a522a4b31eab8b14c98526000701f5018ef902000501f50138ff1ea11e0bb307001901f5010c8701040000110304020e060418180c09031804140c08010301141b000a08ca01db020003000601d9011a838bb0bfb30fced3d0a6850b93ce82bfdf078cbda4bfeb059a9bf08cd703dbefabbff502aee9e1bff9029dc2e6f39330000601a9010181e497bffd06000501a3013cc8ad8ce5050065019e01270bbf03001a02fa01da010bf3024e89a291be990bbf288b098601b5d987a6af5f96a2a6b12ba1b2bfff19fab7f39908d3bda6b30895f3ba9f07dee7f5eb02dcd193b502caa2d1f901d1978bd37c9cdbe145dd83f11fd8eabf13828cd909b7ecb304c3c68902c9b4eb73f4b56de6f922c8bf1eab8b14ded96f000701dc01929d02000601dc01bb1ea11d0bbf06001a02ef01ed01000502ef01b1020003000601de011a99ddf99cb50fdc9ee2aad30b9da8a1d5a90792d3e6f0bd059edfcbb8f103df8db5f1e302b0f1a2a5bf029fbba0aad501b6f794c9d90182d58ed99b5fe98ae3c73cfd86edf34600190198010502ef014c019301280bc903001a039801b0010bdb024ecd99ebd59f0bc9289509862bc784f3891a9182f89f08db80fdb5089d81c6e907e5c68abd02df80c2a302ccc283bf01d2cd8e9539000504bd0199da871ff4b4c91392d2df09c087b504c7beaf02cbd3bd74d9a36ec6bf22e6c91eab8b14f0df26000702850194fb020006028501ed1ea11b0bc90600190285010bd80104000017a902000bcb289709861a9ea1d4c8cf0fdefaccabc90b9fa0db8ceb0793f1f493e7059fd3c48ec303dfe09eaef902b1a5fc86cd029fecf8cfaf01b796e483fb0182ebd9dea15ff9d2efe53d87cc81a92bcec8ca8b1a95c592ed08dcc1dbcf089eb7c9ab07e6f2c1e706e5c982a702dfbd98b902ccfbc0cd02a1edd68d01d2f1c1ef01c7e3d9fb01adf580bb0196d18abd018ed9c0a17c9cdbe15fede3e15ae7c0954f86d1d546a5eba542cbf3a91ff9f6cb1395faad09c1d9cf04c8a39d02cc8ce774edb96ed9cd22eccb1eab8b14f4ad01d7000702b80195c102000502b80139f71ea1310bcb07001a02b801a8010bd502070405010e03030d090c040101020b08100d030114050bd1020405010908050b100502020601200503080112050bcf020700002111021f0f0a130219011c1101040e470005160108070407240118181816020e060102021011000901de01179902000bcf289b09861aa7a98ba1830fe4b2a0adb50ba391cdfbef0796ae8edabb05a1bbb5b9e703e185efa9a502b28fafc8e902a0d0a998e301b7d682f8bf018398efe8ad609ae388a13d9cd6a8952bddcff88f1a9ec9c88908dfc3988308a1a3ceaf07e9cbb0bb02e0b6c4e502cdeebae901d3baa9a37c9cdbe146be8de12084facf139cc9c909c4fe8304c9ecf902ccffbb7595e56effe922f8cf1eab8b14fbc90ca8c30688cf0396cd01d3e76ef93a8b1ea1270bcf0a8b09c70983038101e701a5694d372321150f0b07050301131798010201d5002f0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_11Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block55 (.nil))
      21 3020 0x120a16041317031912060e020301040f000514010f0914011b0f170915071503090b010f00091801020202040202102002090c02311a16011011000c21ab010601d801178fdaee96df06000601d20109f4b99cf7bb06000c01cc0103a6e8b4a7e906000701c601fdd89fb1bf05000601c00173a88ea29105000501bb0135e886d49905006501b601270a9b03001a038e01fd0110850245af90cac49d0a9b26e709860defe9dbdab906a798e3eef704cff8c99e93028d88a1a4fd01a1b893fccb54c88abb9526b884e0db178882ed9d07d880f9df07a1a5ebfb06f0acbcf702b5e1f9a902a5b9befd01b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08b197df0482f7cd02a4d7f766fea961c7fd1edb9b1eab8b12b6dd08b09306929f02e5b101d6b7698d33871cd5210a9b019c001a038e01fe0100051e99010601dd0117aaf1929ffb06000601d7010a808bf5c4c706000c01d10103aad9a796ed06000601cb01028082b18ddb06000601c50174afd0c0b505000501c00136a7a5c8dd05001901bb010509e6014c01b6012801001b01b6011f8b010fc9024680d3b6dff10aa726f309860e8090d7dffd06aecdb3c2f304d5b09d9fff028fc4bbebd101a2f5f0da9755abbb84c926e59aeae717a3908cf107e185aefb07a9e9fb8706f8b788f302b8cdfead02a892add101bbc8b29b5d000501eb01c2e6891cb5d1a71186cab108bb84fb0487d4e102a7aff367f7ad62bad11effa71eab8b12ccb108b9ff0688cf02e8d52f000601eb01c31cd5210aa706001a03a101c501030000040a0a111f1701150332080905010e14000a06c0010601d80117afb4edcc9506000601d2010a8284aefc8906000c01cc0103abac8fd48306000601c6010280b489b2b506000601c00174c69bc5bb05000501bb0136b1eadc9305006501b601270aa903001a03a101f9010fc302468e9ec8e4bf0aa926f509860e82ecc1e0f306afebc0e69d04d6a495f5d1028ff995ccdf01a395c094b955bc8390e726ecdec1e917a7d2a7bf07e2c68d9507ab9ffdc906f9e3c09d02b98ad4c302a8cbeadf01bbece5f55c000501eb01cef7a71cbb93a91189f1ff08bcd7950488b9cf02a7e99d688bc362cddf1f85a91eab8b12cfff08bbd10688cf02e99b2f000601eb01cd1cd5210aa906001a03a101bc01000506ca01020202180a08070117560c0c0000000f00070cff010000001ec5020007000601d30117bcffffd0e306000601cd010a87eddba2cf06000c01c70103ada4c98bc506000601c1010281c992a0c306000601bb017589fcd4cd05006a01b6012601001b01b6011ec4010fb50246b6fffef2a90aaf26fb09860e8affffe3d506b3c5e8d09b04d8fffff6c7029197a2f08901a3f4aec39f55eddbb5c12783a9c6ef17b598f7a907e788a7e307afc2858f06fde8e69b02bac0d78502a9f8a28901bcda81837c9cdbe13ef3ab811ccbd9af1193e8e908c1cde3048ae89902a9959b68c8856387891f97af1eab8b12dae908c0c70688cf02eaed01d3e7698d33eb1cd5210aaf019d001901f3010fa2010400000c200703160220101b1104010c13000a14ba010601e2011889ff90c09d06000601dc010aa8edabd2b106000c01d60103b8a4b99bbb06000601d001028895ef90bd06000601ca017889f8aab305000501c5013884d1e0cb05001901c001050396010a01bb01050396014201b601290ad103001a03a501b9010e9f02489dfdb1c0d70ad1279d09860eb99989f3ab06c8c5caa8e504e8b383a6b902989798e2f701a88df5a1e15887a585bf2883a88e911881febbd70880d4e99d07c7d8aff10794dc92e502c2c88ffb02b1c9b0f701c1c4effd5c000501ef01c1cfff1da9bbd111cc8a9708ddc39d04989ae702b0e3e56b9efb65cbf71ffdd11eab8b13989726000701ef01f49302000601ef01951cd5210ad106001a03a5019c010300001c8f020009000601f1011897caa2c4eb06000601eb010aaed6d7f8f706000c01e50103ba9cf2d2fd06000601df010289aaf7fecb06000601d90178cdd9b9c505000501d40138a4a19aed05001901cf010506c8010a01ca010506c8010501c50101b893bec705000606c8018aecf5d104003d01b6012c01001b01b6011c8e010e890248c6dee7cec10ad727a309860ec1acc7f68d06cc9ff292e304eb8eeda7af0299b5a686a101a8ece3d0c758b8fdaa992899f39397188fc58bc108859783eb07cbfab7b70798e1b8e302c3fe92bd02b2f5e8a101c2b28b8b7c9cdbe140e683d91dba81d711d6818108e2b9eb049ac9b102b28fe36bdbbd6685a1208fd71eab8b13a3810188000701ec01f5e502000601ec01b31cd5210ad706001901ec010e8701040000120419011827090e0901250108030e1500070dea011be7020004000601d80118a595b4c9b906000601d2010ab4c0849fbd06000c01cc0103bc95ac8abf06000601c601028ac080ecd906000601c0017991bac8d705000501bb0138c3f0d58f05006501b601270add03001a03d701e6010df70248efc09ddcab0add27a909860ec9c085f8ef06cffa99fce104edead7a8a5029ad3b3a9cb01a9cbd1ffad58ead5cef328b0be989d189d8bdbab0889d99eb907d09cbefd079ce6dee102c5b494ff02b4a29fcb01c39fa6995c000503d1018ab7b31dcac7dd11dff7eb08e7b0b9049cf7fb02b3bbe16c97ff66becb20a1dd1eab8b13adeb26000702a101f7b702000602a101d11ea1210add06001a03d101f30104000001070081000a000602a20118b7a4a1faa10ed4afadfcc70abca1e9fdc512000c02900103bee0cdff97060006028a01028c86e1ffc106000602840179ebe6dcef05000501ff0138ee85a2e705001901fa010503d0010a01f5010503d0010501f00101ba84f2b505000603d0018ca2f8930184f19aef7c9cdbe159a1efaf54c885bb4f86d1d541bafcab3e81d0e739fcaae92ee0fdb12ca5dea529b49ecb1de0cfe51c9881e91c86feb71ac9ebe341003101b0013801001b01b0011bb1010dd90249a5ece5eee30ae527b1098606d4f2cf8a8904f1bab9feed029ca69aae8301aaca8fe8b559acf5ffeb28ceccf4a518af94c5e3088fdc97a107d5f4c98507a298bc8902c7a6edd702b688948301c4b0f5817c9cdbe141bafcab1de0cfe511ed96a308edf9a104a08bb302b5a1896ce8d7678b8320b9e51eab8b13bca301820007028401f9cf02000502840135f91ea1200ae507001a03c701d8010300001ac3020009000602990118e085d8888b0eece9e884ed0acdddeef19712000c02870103c4c9faa5dd060006028101028fc5fcc9eb06000601fb017bb78a8aa505000501f60139ccf3d1cd05001901f1010503c4010a01ec010503c4010501e70101bcbba2e705000603c4018e8cfbb10186cef4a57c9cdbe15ab6e5e555d58fe915000503c401a897b93ee98bcd07003501c301310af703001a03d401c201050404031020080103020103150701090601010114054aa0918898a10af727c3098606e081c6c88304f9cdf881cf02a080c2988101ace6daf4e75ac1feedf92992ae83b718d7e8b5a1089da2e78b07e2dadfd707aea8ae8302cbc8f59d02ba8dba8101c6f8c6ab69000503c101a897b91e92a1f7128afae108fcdd8b04a7979102b9a5836e9e9d68b78120eff71eab8b13dce126000602910102fec503000502910136d31ea1200af707001a03c101a1010400000006000602960118f6d8a0e58d0efab4fa89bb0ad7b88e86e112000c02840103c7e884d7cb06000601fe010291beb681ad06000601f8017ca881a3c305000501f3013a81cdb2db05001901ee0106e5c982a705000a01e90102a1edd68d05000501e40101bde7da9101adf580bb018f8efd970187ca89c37c9cdbe15b89c48356a3c09f4f86d1d542e4edcf3fa2c8db39fcaae92fdaa9dd2d98d8c129b49ecb3c003501b0013501001b01b0011a89010d85024ae488e2afa70b8127cd098606e69888f8d504fe91d3ade902a28882fdc701ae84e898915b94e7ab8f29b880b6c118eeb3baa708a4e6be8d07e9e8eca107b586c2d502cdf8a48b02bcacebc701c8aec8ed7c9cdbe142e4edcf1eadec81129bc0e70984f88d04ab8fb702bbc3d56f838b6996c7218e811eab8b13eee70ca8c30688cf0381a301d3e76ef937851ea1200b810a8b09c70983038101e701a5694d372321150f0b07050301130d84010301b400270101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,2,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 278 0x118f0200050601fd0100053301f3021b050b0b1b1b2f19040f05010c0510f11200057201dd02020519201b040a182506010103010e110005018201cb0100053501c3020a0e3103111c1b130401110301020101100510c1020d060109071d181801010117250109010101120504000010bd3000050601bb0100052101b5021f030101180f1a1c032d02010c010a02100510b31600053f01b30100050601a7020100001099021b0207181117010716010118150a0607040112050200001091023f091305160218182808030410020e05108f02030000108b3a00050601f50100050601f30100052301e302100c0728080109070817011813010301170212050fe1020300000fe1020100000fc902012600430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block57 (.nil))
      35 331 0x139702000506018f02010000138b022206060a0418300e36050a051389160005019001d90207233706031f1d0106060a0d00054501d1022708190710011817012c010201090c04100512cf0213120f30301701060601030104040e0504000012cd020f0810301402010118090b040d0104040201124000051601b902180c044b01181a0b0202010501010e0502000012a302010000129f02140617010e0a141703010130020a050202041205129d02030000128d3a00050601ff0100050601f50100054f01eb02020144040e03010204180e0208190e0511e90203000011e102100e290d041a2a16020b010108012900081801c3021202040f21041c0e022f01020b090102101300052601b90100050601b30201000011af02100f0401042b05141303012c1101090101011205020000119d0224151b0844130d010a020a05119b02033200450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block58 (.nil))
      36 258 0x15d50200051a01c10210031b14071306272d010b010c0502000015b50201000015a30208190108100e6a170136070c0c05159f02030000158b3200053901ff020e0802290204010b2514030104140d010a01120514fb1800054501e70208100a26041818151d04070604020e0502000014dd1700050601b70100050601ab01000506019b020100001497020a18090e05121505340903090c05149302030000148d1e00050601fd0100053401f9021a082f022a1f11070e03010201020101100513f70216022f1702060b1c03180d0206040e0513f50205000013e92f00050601d10201000013a5020407091b05131204023511040c0513a302031a00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block59 (.nil))
      36 280 0x19c30200050601af0100050601a50201000019910700052101f3020a080a0e1d0518170118250204030201100518ed0203000018cb1c00050601b90100050601053e011895021207140d092f060106121a1004010101100518911700051701e1021b03362b0512120c020f02060c0517dd1200055501b70100050601af02010000179f0204210c0c0e0a3b0d021005020c05179b021d070e0719021815020f06011b0d0107030112051799020500001797021b190804141602180414170102021104100517930203000017875000050601ef0201000016c302060201012e02090d0260150132031501100516bf0203000016970203050118161a12051603090f02100304100516950203000015fd02013f00450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1291,2,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block60 (.nil))
      26 1801 0x20ed02000a9126dd098601e6ea8df7dffd4cf8d9fd9fff48d58dbf839b44eb98f0ad97189caf95818916f988a5b9dd0ec49ca69a9f06cdc785ddb104ec89b7b3b50299ed81f4bb01a98e9adfbd53f5a1fdff28a1edfead16f1b7e8970886e2e68907d0bda2dd02b3b2cabb6b000601d101b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708a8fcdd03feffa702a2b9a56699bb60e8b71ebd911eab8b12a4d708a7f9068c9d02e2d301d4e5698d32d51cd5260a9144001a01d101ec01020000000a9526e1098601e7c59dbcc1b14d9789e9c0bb48f1e595e2c74586af94b6b318a5f787a0ed17828fdc92910ec9fad193db06d094eadab504edfe9b86c9029adca3c8e701a9d0fbdef15496b296bb28b1e0c1a116fabc9db30889f9d9ed07d3bedf9102b4abf6e76d000701d10180e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308aca1910480c98302a3abf966c1e7618ed31ec9951eab8b12abf308ab9d068ed102e3df01d5b9698d32e91cd5260a9543001a01d101c301000601d1019726e3098601e7f2e59ef28b4da6a1dfd0d949809181929d4593faa6bb8118aadb80b0df1786d3b7beab0ecce9e6d0b906d1bbdd98f704eef8ccf093029b93f4b2fd01a9f2ac9ecb54a6faa2d928b9d9e2db16fefeb881088bc593df07d4ffbdab02b4e8ccfd66000701d101a594cb549cc3c53de1dc991c89c19710ec8dc108adf3ab0481adf102a3e5a366d5fd61a1e11ecf971eab8b12afc108acef068feb02e4a501d5e3698d32f31cd5260a9743001a01d101af01000601d1019b26e7098601e8cdf4e3d3bf4dc4d1cbf195499ce8d7f1c945af90cac49d18b4a2f2d0c3178fdaee96df0ed2c891c9f506d489c295fb04f0edb0c3a7029c839687a901aab58d9dff54c88abb9528c9cca5cf178882ed9d088edc87c307d880f9df02b5e1f9a966000601d101b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08b197df0482f7cd02a4d7f766fea961c7fd1edb9b1eab8b12b6dd08b09306929f02e5b101d6b7698d33871cd5260a9b44001901d101208702000601d101a726f3098601eadfa3b1f7db4e9fe190d2c949f2efdc8fcd4680d3b6dff118d0fac9afef17aaf1929ffb0ee3e392b6a930000701d101f6cbdbbce3029ed0fb84ad01abfdb09c9b55abbb84c928f9a3eeab17a3908cf10898a0e2ef07e185aefb02b8cdfead2f000701d101c8b29b03000501d101c2e6891cb5d1a71186cab108bb84fb0487d4e102a7aff367f7ad62bad11effa71eab8b12ccb108b9ff0688cf02e8d52f000601d101c31cd5260aa706001a01d1019501000601d101a926f5098601eb8ceb94a8b54eaef986e2e74a819bc7bfa3468e9ec8e4bf18d5dec2bfe117afb4edcc950ee6d2a7f38730000701d101f7c68da6ad029f88cbeec301ac9ee0dbf555bc8390e729819d8fe517a7d2a7bf0899ec9ce107e2c68d9502b98ad4c32f000601d101bbece5f504000501d101cef7a71cbb93a91189f1ff0b000501d10188b9cf02a7e99d688bc362cddf1f85a91eab8b12cfff08bbd10688cf02e99b1f000601d101cd1cd5260aa906001901d1011f8302000601d101af26fb098601ec95c2bbbac34edcc0e993c14aac9f89cea546b6fffef2a918e48aadefb717bcffffd0e30eef9fe8a9a130000601d10104fab5a2e38b02a0afbead8501ad82f29b8355eddbb5c1299988f49317b598f7a9089ececab707e788a7e302bac0d78530000601d101bcda81837c9cdbe13ef3ab811ccbd9af1193e8e914000501d1018ae89902a9959b68c8856387891f97af1eab8b12dae908c0c70688cf02eaed01d3e7698d33eb1cd5260aaf2b001901d1011ecd01010000000ad1279d098601f29c86c3f6bd50ded7c1a7bf4ca088aaf8db489dfdb1c0d719b5adb8fdc91889ff90c09d0fa081d5b1df38000701d4018ad5f1e5f502a7e19cb9fb01b1baaad5fd5887a585bf2aa096aced1881febbd708b9d1a2c90880d4e99d02c2c88ffb02b1fcc7f901c1c4effd39000501d401c1cfff1da9bbd111cc8a9708defeb304989ae702b196eb6b9efb65dcf91ffdd11eab8b13989726000701d401f49302000601d401951cd5260ad106001a01d401c1010100001c9702000ad727a3098601f3a4ddeb88cb518c9fa3d8994ccb8bed87dd48c6dee7cec119c3d9a4ad9f1897caa2c4eb0fa8cf95e7f909e4f5d1bbab058dc587a2d302a9888ef8bd01b29ebc958b58b8fdaa992ab882919b188fc58bc108beb3d09f08859783eb02c3fe92bd02b2f5e8a101c2b28b8b7c9cdbe140e683d91dba81d711d6818108e2b9eb049ac9b102b28fe36bdbbd6685a1208fd71eab8b13a3810ca8c30688cf02f5e501d3e76ef935b31cd5260ad70a8b09c70983038101e701a5694d372321150f0b07050301131c96010200001bed0212081e011407041417010a0e180d090310051be7020300001bb90206020d0b0101180e180304170418120710051bb7020300001ac9020100001a8f0201029900310101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1291,1,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 274 0x118f0200050601fd0100053901f30215061403020d0b040e170501191c1302100510f11600057001dd02140b0527050b0a0311360406070601021200067c01cb0100053501c302041a04011811015e1b053b0b02010e0510c1021403090f051107040e1b0317011a070706010101140504000010bd3000050601bb0100051d01b5021805021e0b3d1e03030a02010c0510b31200053b01b30100050601a70201000010990205180b0a03290501190b030a03060b0510050200001091024c041a1110200104050b03020c05108f02030000108b3600050601f70100050601f30100052301e30213030103110304180429032b11090101010112050fe1020300000fe1020100000fc902012600430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1291,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block62 (.nil))
      35 345 0x139702000506018f02010000138b0205010111071812720a1a141505030e0513891a0005019901d9024102160718180c05030301170d0c090308051400064801d102040d0201040711182b012f01041102030201120512cf02090401341101910811020509010e010e0504000012cd026a0707302a0204180b0a0201090102050602124300051801b902640f342e01010d0c0d0b0306030408110006019a0112a302010000129f021e02230d18120301022c0403070f0e05129d02030000128d2100050601ff0100050601f50100054b01eb020d01480c110303171302090e06010e0511e90203000011e10207170107290e07010129110807012900061601c302100c5903030d0b120208060805030e1100052401b90100050601b30201000011b10211020718160218181316070902010c011005020000119f02121925071001130201022d03090308051005119b02033600450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_11Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1291,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block63 (.nil))
      36 300 0x15d50200052d01c3020c0e182c0c0e1a0624070a0515c10222091d1804120a030904181802070907100504000015b50201000015a302010b01111f181701070e0219090708011005159f02030000158b4900054801ff020518020c0b0d0c11070d23090f010e0514fb1400055c01e9020a0806180b030901141803011c1e0e01100514e702180c04080c012333060708010c0504000014dd2a00050601b70100050601ad01000506019d0201000014970213070e0a1701290403180b050c05030d1005149302030000148d2200050601fd0100053401f90211072308042a0605080c141604030e0513f7021308030e0c0d0a012f01042c090b0104100513f50205000013eb2f00050601d30201000013a50204031b01594f0e36201301010c0513a302031a00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1291,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block64 (.nil))
      36 298 0x19c50200050601af0100050601a50201000019910700051f01f3021801300b0413080501180207020e0e0518ed1400052501cd0100050601b90201000018b1020206122301250b170104260202030e0518af020300001895024305180b0d18120401010711160205110201120518913700051b01e102080d0b01111708581e0217011803070f100517dd1600055401b70100050601af02010000179f021e020c0c0d07032e02191b0d010501021005179b020205010511071b01b0020c14050c051799020500001797020518011305180d0b13011c0307070701100517930203000017874f00050601ef0201000016c302120d0e1b1301151e01180901020d0e0516bf0203000016990213051808020a2d1b041b0c0a0c0516950203000015fd02013900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_11Block65 (.nil))
      26 2353 0x20ef02000a9126dd098601dad5eca4b3e148f1f9b6e6cb44eb98f0ad97419b8ba2f9c316f988a5b9dd15deaeb6a8c10de29ec9d5eb06a182a1bea504cbb4edf1f9028b80e0bfb701a09a86d9a14fbfbfdccb2692b2add115d791b0c307d0bda2dd079d85e5c102b3b2cabb02a39a8db701b8b7f9bd75000501d401bda8bf1bf8fb9110e296d708a8fcdd03feffa702a2b9a56699bb60e8b71ebd911eab8b12a4d708a7f9068c9d02e2d301d4e5698d32d51cd5260a913b001a01d401ee01000501d401c502000a9526e1098601dbac95bcf2a5498edcbefbb74586af94b6b341b4eaac9e8f17828fdc929115e6f8e48a850de7d69dd7d706a3bebc84f904cd9cdf9d9d028bea9481d301a0d9a5cde54fdef0c9b726a1b9dbd515dfd8f18f07d3bedf91079ff2fb8502b4abf6e702a48d87d301b980e0f174000501d401d5cafb1c83ff9510e8e5f308aca1910480c98302a3abf966c1e7618ed31ec9951eab8b12abf308ab9d068ed102e3df01d5b9698d32e91cd5260a953b001a01d401c401000501d401b102000a9726e3098601dbd7aa8991c7499d8e8385ed4593faa6bb8141c1d9f0f0b51786d3b7beab15eb9dfafae70deab287d8cd06a4dcc9a8a304ce90d7f2ef028c9eede2e101a0f8f588874feec8ffed26a8fdb2d715e3fcd1b507d4ffbdab07a1a9c5e702b4e8ccfd02a4c6c4e101b9a594cb74000501d401e1dc991c89c19710ec8dc108adf3ab0481adf102a3e5a366d5fd61a1e11ecf971eab8b12afc108acef068feb02e4a501d5e3698d32f31cd5260a973b001a01d401b001020000208902000a9b26e7098601dcadd3a1d08b49b9f18b9ad945af90cac49d41dbb8fa9581178fdaee96df15f3e8a8dcab0defe9dbdab906a798e3eef704cff8c99e93028d88a1a4fd01a1b893fccb508df9ecd926b884e0db15ecc4928107d880f9df07a496dbab02b5e1f9a902a5b9befd01b9edfbff75d798953df9fed51c94c59b10f2dcdd08b197df0482f7cd02a4d7f766fea961c7fd1edb9b1eab8b12b6dd08b09306929f02e5b101d6b7698d33871cd5260a9b01ba001901d401208802000501d4019702000aa726f3098601deb0ceeb8bd74a909aa3d99d4680d3b6dff142a8d69682e517aaf1929ffb168dc7b280f70e8090d7dffd34000701d401d5b09d9fff028fc4bbebd101a2f5f0da9755abbb84c926e59aeae717a3908cf107e185aefb07acde9bf702b8cdfead02a892add101bbc8b29b39000501d401c2e6891cb5d1a71186cab108bb84fb0487d4e102a7aff367f7ad62bad11effa71eab8b12ccb108b9ff0688cf02e8d52f000601d401c31cd5260aa706001a01d40196010200001f8502000aa926f5098601dedbe3b7aaf94a9ecbe7e3d3468e9ec8e4bf42b5c5dad58b17afb4edcc951691ecc8f1d90e82ecc1e0f33a000701d101d6a495f5d1028ff995ccdf01a395c094b955bc8390e726ecdec1e917a7d2a7bf07e2c68d9507ae94e6d902b98ad4c302a8cbeadf01bbece5f539000501d101cef7a71cbb93a91189f1ff08bcd7950488b9cf02a7e99d688bc362cddf1f85a91eab8b12cfff08bbd10688cf02e99b2f000601d101cd1cd5260aa906001901d1011f8402000603a501af26fb098601dfdda19c88df4ac9e0b482f546b6fffef2a942dc94a8cbfd17bcffffd0e3169edc8dc3ff0e8affffe3d530000701d401d8fffff6c7029197a2f08901a3f4aec39f51aaee8cf52783a9c6ef1697a9d4fd07e788a7e307b2b8c6ff02bac0d78502a9f8a28901bcda81837c9cdbe13ef3ab811ccbd9af1193e8e908c1cde3048ae89902a9959b68c8856387891f97af1eab8b12dae908c0c70688cf02eaed01d3e7698d33eb1cd5260aaf79001901d4011ecf010100001cc302000ad1279d098601e5baffac9ca14cbeaab9b48b489dfdb1c0d744b6fcb7c3831889ff90c09d16e7d492c1810eb99989f3ab3b000701d101e8b383a6b902989798e2f701a88df5a1e153b5cdaa8b2883a88e9116e089ba830880d4e99d07cad8be8102c2c88ffb02b1c9b0f701c1c4effd39000501d101c1cfff1da9bbd111cc8a9708ddc39d04989ae702b0e3e56b9efb65cbf71ffdd11eab8b13989726000701d101f49302000601d101951cd5260ad106001a01d101c201000603a501d727a3098601e6bcbd90fa874ce9bf85d3ad48c6dee7cec144ddcb85b9f51897caa2c4eb16f4c3d793a70ec1acc7f68d30000701d401eb8eeda7af0299b5a686a101a8ece3d0c753e4d6cdad2899f3939716ecf4daf508859783eb07cefc9ea702c3fe92bd02b2f5e8a101c2b28b8b7c9cdbe140e683d91dba81d711d6818108e2b9eb049ac9b102b28fe36bdbbd6685a1208fd71eab8b13a38164000701d401f5e502000601d401b31cd5260ad706001901d4011c97010100001bef02000add27a9098601e7bdfaf5d7ed4d94d3d1f2cf48efc09ddcab458499d3b0e718a595b4c9b91781b39be5cd0ec9c085f8ef3b000701d101edead7a8a5029ad3b3a9cb01a9cbd1ffad5493dff0cf28b0be989d16f9dffbe70889d99eb907d39ffecd02c5b494ff02b4a29fcb01c39fa69939000501d1018ab7b31dcac7dd11dff7eb08e7b0b9049cf7fb02b3bbe16c97ff66becb20a1dd1eab8b13adeb26000701d101f7b702000601d101d11ea1260add06001a01d101ee01020000000ae527b1098601e8eacda6d4f54dce99e29ca749a5ece5eee345b7d7e5f9ff18b7a4a1faa11792c7f7a8d50ed4afadfcc737000701d401f1bab9feed029ca69aae8301aaca8fe8b554d2c1caa728ceccf4a5178aeefcff088fdc97a107d8faa9d502c7a6edd702b688948301c4b0f5817c9cdbe141bafcab1de0cfe511ed96a308edf9a104a08bb302b5a1896ce8d7678b8320b9e51eab8b13bca364000701d401f9cf02000501d40135f91ea1260ae507001901d4011bb9010100001acb02000af727c3098601ebef86d4eea74ecfd7c6fa8d4aa0918898a146abc3cfded518e085d8888b17b996c59fc70eece9e884ed09a2f6b0dbe704f9cdf881cf02a080c2988101ace6daf4e755dfddb48d2992ae83b717b1b0dfd5089da2e78b07e5e5cac702cbc8f59d02ba8dba8101c6f8c6ab7c9cdbe142a897b91e92a1f7128afae108fcdd8b04a7979102b9a5836e9e9d68b78120eff71eab8b13dce10ca8c30688cf02fec501d3e76ef936d31ea1260af70a8b09c70983038101e701a5694d372321150f0b07050301131aca010200001a91020a01070e06180c0b12073a0606030e051a8f020301f100310101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block67 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1223component_11Block49 hcut03 hcut04) (.cons rankEight1155Head1223component_11Block48 (.cons rankEight1155Head1223component_11Block47 (.nil))))
      25 2128 0xa9526e7098601dcaed3d298ff49ba9bf0ddd545afb8ffc08941b4eaac9e8f178fe8aac08315e6f8e48a850deff1e6a6b506a79cba91bb04cffba28ce7028d89be85e901a1b8f283bf4fdef0c9b726b89b938f15dfd8f18f07d885b78307a1aa89af02b5e3ade502a48d87d301b9eee8a375d798953dfaa2e11c94d5cf10f2e6c908aca1910482f9f902a3abf966fee5618ed31ec9951ebd9112abf308ab9d068ed102e3df01d5b9698d32e91cd5260a9501b2001901d10120870200060bc6019726e9098601dcda81f4fa8549c8d5fca8d745bd8c9c90d341c1d9f0f0b51794aededaf115eb9dfafae70df2cf9f9cf706a8bba5bbd904d0efdfdefd028dbeb793f301a1d8d4a5c54feec8ffed26bfe3a7b515e3fcd1b507d9c787f107a2e0f89502b6a0a88702a4c6c4e101ba93b1d170000501d40186bb9b1c9a9af510f6909308adf3ab0483dfa302a3e5a367938761a1e11ecf971ebd9112afc108acef068feb02e4a501d5e3698d32f31cd5260a973b001a01d401f3010100001fcd02000a9b26ed098601ddb0debabc9149e5ca93bedb45d8b2d5b1e741dbb8fa9581179dbbc790cd15f3e8a8dcab0df88a9189fb06aaf8fc909504d2d8db83a9028ea8a9b08701a29898e9d1508df9ecd926cef3d08115ecc4928107dccaa9cd07a5ced5e102b79a9ccb02a5b9befd01badcc4ad75d798953e9eec8f1ca5a5c110fce3a708b197df0485a9f702a4d7f767bbcb61c7fd1edb9b1ebd9112b6dd08b09306929f02e5b101d6b7698d33871cd5260a9b01ba001901d4011f01000603a801df02000aa726f9098601dfb4f48b82b54abca6d980e746aaa68195a342a8d69682e517b8e280b1e1168dc7b280f70e88bae6d18734000701d401d893ccf0ad0290e68084c301a3d6e6b5f550ec8cb39d26fca4c9e516869ad3e507e5d48ee107ae97eec502ba87fa9702a892add101bcb7fcc139000501d401e7feeb1cc6c5a51190dce308bb84fb048a89f302a7aff368b59762bad11effa71ebd9112ccb108b9ff068c9d02e8d52f000601d401c31cd5260aa706001a01d401de01000501d401cd02000aa926fb098601dfe0a2ade3bb4acae0e4cbe946b7f99de5ed42b5c5dad58b17bda8b4cccf1691ecc8f1d90e8b989fc7c934000701d401d9888ac2c302919af992cd01a3f6c8d7fb50fbe4e9d32783ecde8b168abeb48b07e795dfcf07afceddab02bac4f4b902a8cbeadf01bcdcc5ef7ce6cef33ef497a51ccc8acb119486ad08bcd795048aef9d02a7e99d68c9b962cddf1f85a91ebd9112cfff08bbd1068c9d02e99b6d000601d401cd1cd5260aa906001a01d401cc010200001e9902000aaf2781098601e0e2ad9686cd4af68f87acef46e0f2f3d7cb42dc94a8cbfd17cafbd19d99169edc8dc3ff0e93b0caab8f3a000701d401dbe5c3b9850292b9e4bceb01a4d5efbe8d51aaee8cf5279ac59afd1697a9d4fd07ebdad29907b3f3a9dd02bbfbe39f02a9f8a28901bdcaa1f97ce6cef33f98e0d31cdcdabd119e838b08c1cde3048d9f9b02a9959b69869f6387891f97af1ebd9112dae908c0c7068c9d02eaed01d4e5698d33eb1cd5260aaf79001901d4011e98010200001c9302000ad127a3098601e6c3bfe4f8b34cebeacca89148c8f9dab1b544b6fcb7c3831898a8c8e5e716e7d492c1810ec1e59289f13b000701d101eba1dbadfb0299bdefac9501a8f1f680f353b5cdaa8b289b8ff48316e089ba830885b6b0e707cc9885a302c48881e102b1c9b0f701c2b881877ce6cef340e880ad1dbaf4c311d6c5f508ddc39d049ad9e502b0e3e56bdee165cbf71ffdd11ebd911398970ca8c306b2dd02f49301dfa56fbb35951cd5260ad179001901d1011c9202000604f601d727a9098601e7c5cacd9bc54d9798ef899748f1f3b0a39344ddcb85b9f518a5fbe5b6b116f4c3d793a70ec9fdbcedb730000701d101edff94a4bd029adcdad6b301a9d19ce78553e4d6cdad28b1e8b0f516ecf4daf50889fba3b107d0bcd1d502c5bef0c702b2f5e8a101c3a5dd9139000501d1018cc9db1dcbc4b511e0c2d308e2b9eb049d89e302b28fe36c9bc76685a1208fd71ebd9113a38126000701d101f5e502000601d101b31cd5260ad706001a01d101e901000504f6010add27af098601e8c7d5b5bed74dc2c791ea9d499aed8694f1458499d3b0e718b3cf8286fb1781b39be5cd0ed295e7d0fd31000701d401f0dccd9aff029bfbc680d101aab0c3cd975493dff0cf28c8c0ede716f9dffbe7088ec095fb07d4e19e8702c6f5dfad02b4a29fcb01c493b99b39000501d401b193891ddc94a711eabfb108e7b0b9049fb9e102b3bbe16cd8ad66becb20a1dd1ebd9113adeb26000701d401f7b702000601d401d11cd5260add06001a01d401c1010100001b8f02000ae527b7098601e9f58ec0c2ef4dfcafc096a549d1b9f8d79945b7d7e5f9ff18c5e8d2f2b31792c7f7a8d50edd8bcbab853a000701d101f4aec3e3d7029dcfaab8f901abafccd5af54d2c1caa728e6e1beff178aeefcff0894c6d9b307dabcd99f02c8e9c8b502b688948301c5a5ded37ce6cef341e1f4f11df2a9bf11f7e5d908edf9a104a2cf8902b5a1896da9b5678b8320b9e51ebd9113bca364000701d101f9cf02000501d10135f91cd5260ae507001901d1011b8e01020000000af727c9098601ecfbaef9aca54efebaa8b9b74acca6faacb346abc3cfded518eee2a8e49117b996c59fc70ef5d4cbd5d709a8b8bbece504fcc6eec79d02a1abecb7d301adcdc187e555dfddb48d29aaeaf5d517b1b0dfd508a295b19107e7aabeb502cd8e94e702ba8dba8101c7eef2f17ce6cef342cfd0fb1ea499951295dbf308fcdd8b04a9df8302b9a5836edfe768b78120eff71ebd9113dce10ca8c3068c9d02fec501d4e56fbb36d31eb3260af70a9109c70983038101e701a5694d372321150f0b07050301131aa1010101d5002f0101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_11Block68 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons (rankEight1155Head1223component_11Block67 hcut03 hcut04) (.cons rankEight1155Head1223component_11Block66 (.cons rankEight1155Head1223component_11Block61 (.cons rankEight1155Head1223component_11Block56 (.nil)))))))
      18 1027 0x51a020113031a18180b08050903060202031213000a07d701e3020003000601f10116f988a5b9dd06000601eb0109eadefde1f106000c01e50103a3caa9f5fb06000701df01fbdfe5f9fd05000601d90172b79788f305000501d40135b3acf38b05001901cf01050490010a01ca010507d7010501c50101aedcbba101adf580bb0183dee9870f003d01b6012c0a9103001a03fc01e20110b30244eb98f0ad970a9126dd09860de29ec9d5eb06a182a1bea504cbb4edf1f9028b80e0bfb701a09a86d9a153f5a1fdff2692b2add116f1b7e89707d0bda2dd079a97dfb106e9cea8a502b3b2cabb02a39a8db701b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708a8fcdd03feffa702a2b9a56699bb60e8b71ebd911eab8b12a4d708a7f9068c9d02e2d301d4e5698d32d51cd5210a91019c001a03fc01b10104000015010115051404022d010e0a1301030d02060203140000001803020127091701031202013f040402102e000738016806010401010102181503180e050401151109010e0404031819000518013806051d130102022d030a0e090f120402011213000e06e5010601dd0117828fdc929106000601d70109eecff0d0f506000c01d10103a4effaf0a706000701cb01fcc396c3b105000601c50172e4ad92ff05000501c00135c8b799f705001901bb010503c7014c01b601280a9503001a03cc01b90110a1024586af94b6b30a9526e109860de7d69dd7d706a3bebc84f904cd9cdf9d9d028bea9481d301a0d9a5cde55496b296bb26a1b9dbd516fabc9db307d3bedf91079d83e4b506eca796f902b4abf6e702a48d87d301b980e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308aca1910480c98302a3abf966c1e7618ed31ec9951eab8b12abf308ab9d068ed102e3df01d5b9698d32e91cd5210a95019c001a03cc019c010300001402030102190f04060e0a0b08052c110b0117000618010203010202181419030e05030101131b19021213000b039f0120a5020004000601e2011786d3b7beab06000601dc0109f0c8aa88b706000c01d60103a5c2e3adbd06000701d001fcf4eee88b05000601ca0172faf8988505000501c50135d2fcadad05001901c00106e5c982a705000a01bb0102a1edd68d05004201b6012901001b01b60120a4011095024593faa6bb810a9726e309860deab287d8cd06a4dcc9a8a304ce90d7f2ef028c9eede2e101a0f8f5888754a6faa2d926a8fdb2d716fefeb88107d4ffbdab079eb9e6f706edd3cea302b4e8ccfd02a4c6c4e101b9a594cb549cc3c53de1dc991c89c19710ec8dc108adf3ab0481adf102a3e5a366d5fd61a1e11ecf971eab8b12afc108acef068feb02e4a501d5e3698d32f31cd5210a970a8b09c70983038101e701a5694d372321150f0b07050301131092010401ba00190101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1223component_11_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1223component_11Block68 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2_H3_R1_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false),(1283,1,false)] 1285 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false),(1289,1,false)] 1291 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false),(1307,1,false)] 1309 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false)] 1309 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false)] 1281 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1223component_11_closed hcut01 hcut02 hcut03 hcut04)
