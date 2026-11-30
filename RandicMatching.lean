import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A sharp uniform constant in the Randić matching bound

Akbari, Ghasemi Nezhad, Ghazizadeh, Haslegrave and Tohidi (arXiv:2402.12884v2,
Conjecture 9 and the remark after it) ask for a uniform constant and suggest 1.
Counting matching and nonmatching edges separately proves that constant and
gives a uniform lower bound with leading coefficient 3/2. The two
Cauchy–Schwarz steps build on the proof by @vjdad4m in Left to Solve PR #37560.
-/

namespace RandicMatching

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def degreeProduct (d : G.Dart) : ℝ :=
  (G.degree d.fst : ℝ) * G.degree d.snd

private noncomputable def geometricMean (d : G.Dart) : ℝ :=
  Real.sqrt (degreeProduct G d)

/-- Each undirected edge has two orientations. -/
noncomputable def randic : ℝ :=
  (∑ d : G.Dart, (geometricMean G d)⁻¹) / 2

/-- An indexed matching has distinct endpoints across all edges. -/
structure IndexedMatching (k : ℕ) where
  left : Fin k → V
  right : Fin k → V
  adj : ∀ i, G.Adj (left i) (right i)
  distinct : Function.Injective (fun p : Bool × Fin k => if p.1 then left p.2 else right p.2)

omit [DecidableEq V] in
private theorem prod_pos (d : G.Dart) : 0 < degreeProduct G d := by
  exact mul_pos (by exact_mod_cast (G.degree_pos_iff_exists_adj _).mpr ⟨_, d.adj⟩)
    (by exact_mod_cast (G.degree_pos_iff_exists_adj _).mpr ⟨_, d.adj.symm⟩)

omit [DecidableEq V] in
private theorem geom_pos (d : G.Dart) : 0 < geometricMean G d :=
  Real.sqrt_pos_of_pos (prod_pos G d)

omit [DecidableEq V] in
private theorem total_degree :
    (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

omit [DecidableEq V] in
private theorem degreeProduct_sum :
    (∑ d : G.Dart, degreeProduct G d) ≤ (2 * (G.edgeFinset.card : ℝ)) ^ 2 := by
  let f : V × V → ℝ := fun p => (G.degree p.1 : ℝ) * G.degree p.2
  let emb : G.Dart ↪ V × V := ⟨Dart.toProd, Dart.toProd_injective⟩
  calc
    _ = ∑ p ∈ (univ : Finset G.Dart).map emb, f p := (sum_map _ _ _).symm
    _ ≤ ∑ p : V × V, f p := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => by
      dsimp [f]; positivity)
    _ = (2 * (G.edgeFinset.card : ℝ)) ^ 2 := by
      rw [← univ_product_univ, sum_product]
      change (∑ a : V, ∑ b : V, (G.degree a : ℝ) * G.degree b) = _
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, total_degree]
      ring

omit [DecidableEq V] in
private theorem reciprocal_cauchy (S : Finset G.Dart) :
    (S.card : ℝ) ^ 2 ≤
      (∑ d ∈ S, geometricMean G d) * (∑ d ∈ S, (geometricMean G d)⁻¹) := by
  simpa using Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun _ => (1 : ℝ)) (f := geometricMean G) (g := fun d => (geometricMean G d)⁻¹)
    (fun d _ => (geom_pos G d).le) (fun d _ => inv_nonneg.mpr (geom_pos G d).le)
    (fun d _ => by rw [mul_inv_cancel₀ (geom_pos G d).ne']; norm_num)

omit [DecidableEq V] in
private theorem residual_bound (S : Finset G.Dart) :
    (S.card : ℝ) * Real.sqrt (S.card : ℝ) ≤
      (2 * (G.edgeFinset.card : ℝ)) * (∑ d ∈ S, (geometricMean G d)⁻¹) := by
  let N : ℝ := 2 * (G.edgeFinset.card : ℝ)
  let P : ℝ := S.card
  let A := ∑ d ∈ S, geometricMean G d
  let B := ∑ d ∈ S, (geometricMean G d)⁻¹
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA : 0 ≤ A := sum_nonneg (fun d _ => (geom_pos G d).le)
  have hB : 0 ≤ B := sum_nonneg (fun d _ => inv_nonneg.mpr (geom_pos G d).le)
  have h₁ : P ^ 2 ≤ A * B := reciprocal_cauchy G S
  have hmass : (∑ d ∈ S, degreeProduct G d) ≤ N ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ => (prod_pos G d).le).trans
      (degreeProduct_sum G)
  have h₂ : A ^ 2 ≤ P * N ^ 2 := by
    have c := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (r := geometricMean G) (f := fun _ => (1 : ℝ)) (g := degreeProduct G)
      (fun _ _ => zero_le_one) (fun d _ => (prod_pos G d).le)
      (fun d _ => by simp [geometricMean, Real.sq_sqrt (prod_pos G d).le])
    have c' : A ^ 2 ≤ P * (∑ d ∈ S, degreeProduct G d) := by simpa [A, P] using c
    exact c'.trans (mul_le_mul_of_nonneg_left hmass hP)
  have hroot : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt hP
  have hroot0 : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
  have h₃ : A ≤ Real.sqrt P * N := by
    apply (pow_le_pow_iff_left₀ hA (mul_nonneg hroot0 hN) (by decide : (2:ℕ) ≠ 0)).mp
    rwa [mul_pow, hroot]
  change P * Real.sqrt P ≤ N * B
  rcases hP.eq_or_lt with h | h
  · simpa only [← h, zero_mul] using mul_nonneg hN hB
  · apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos h)
    calc
      Real.sqrt P * (P * Real.sqrt P) = P ^ 2 := by nlinarith only [hroot]
      _ ≤ A * B := h₁
      _ ≤ Real.sqrt P * (N * B) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₃ hB

private theorem two_mul_geom_le_edgeCount_add_one (d : G.Dart) :
    2 * geometricMean G d ≤ (G.edgeFinset.card : ℝ) + 1 := by
  let A := G.incidenceFinset d.fst
  let B := G.incidenceFinset d.snd
  have hi : A ∩ B = {d.edge} := by
    ext e
    have hset := G.incidenceSet_inter_incidenceSet_of_adj d.adj
    have he := Set.ext_iff.mp hset e
    simpa [A, B, Dart.edge] using he
  have hs : A ∪ B ⊆ G.edgeFinset :=
    union_subset (G.incidenceFinset_subset _) (G.incidenceFinset_subset _)
  have h := card_union_add_card_inter A B
  rw [hi, card_singleton] at h
  have hd : G.degree d.fst + G.degree d.snd ≤ G.edgeFinset.card + 1 := by
    have hc := card_le_card hs
    have ha : A.card = G.degree d.fst := G.card_incidenceFinset_eq_degree _
    have hb : B.card = G.degree d.snd := G.card_incidenceFinset_eq_degree _
    rw [← ha, ← hb, ← h]
    exact Nat.add_le_add_right hc 1
  have hab : (G.degree d.fst : ℝ) + (G.degree d.snd : ℝ) ≤ (G.edgeFinset.card : ℝ) + 1 := by
    exact_mod_cast hd
  exact (two_mul_le_add_of_sq_le_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Real.sq_sqrt (prod_pos G d).le).le).trans hab

private theorem uniform_weight_bound (S : Finset G.Dart) :
    2 * (S.card : ℝ) ≤ ((G.edgeFinset.card : ℝ) + 1) * (∑ d ∈ S, (geometricMean G d)⁻¹) := by
  have h (d : G.Dart) :
      (2 : ℝ) ≤ ((G.edgeFinset.card : ℝ) + 1) * (geometricMean G d)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (geom_pos G d)]
    exact two_mul_geom_le_edgeCount_add_one G d
  have hsum := sum_le_sum fun d (_ : d ∈ S) => h d
  simpa [mul_sum, mul_comm] using hsum

omit [DecidableEq V] in
private theorem size_of_darts :
    (Fintype.card G.Dart : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
  exact_mod_cast G.dart_card_eq_twice_card_edges

private theorem matching_and_residual {k : ℕ} (matching : IndexedMatching G k) :
    let m : ℝ := G.edgeFinset.card
    let r := randic G
    (k : ℝ) ≤ m ∧
    (k : ℝ) ^ 2 + 2 * (Real.sqrt ((m - k) / 2)) ^ 3 ≤ m * r ∧
    2 * m ≤ (m + 1) * r ∧
    (m = 3 → k = 2 → (11 / 6 : ℝ) ≤ r) := by
  classical
  let m : ℝ := G.edgeFinset.card
  let make (p : Bool × Fin k) : G.Dart :=
    if h : p.1 = true then ⟨(matching.left p.2, matching.right p.2), matching.adj p.2⟩
    else ⟨(matching.right p.2, matching.left p.2), (matching.adj p.2).symm⟩
  have hfst (p : Bool × Fin k) :
      (make p).fst = if p.1 then matching.left p.2 else matching.right p.2 := by
    rcases p with ⟨b, i⟩; cases b <;> simp [make]
  have hinj : Function.Injective (fun p => (make p).fst) := by
    intro a b h
    exact matching.distinct ((hfst a).symm.trans (h.trans (hfst b)))
  let first : G.Dart → V := fun d => d.fst
  let M := (univ : Finset (Bool × Fin k)).map ⟨make, fun _ _ h => hinj (congrArg first h)⟩
  let S := univ \ M
  let A := ∑ d ∈ M, (geometricMean G d)⁻¹
  let B := ∑ d ∈ S, (geometricMean G d)⁻¹
  have hA : 0 ≤ A := sum_nonneg (fun d _ => inv_nonneg.mpr (geom_pos G d).le)
  have hB : 0 ≤ B := sum_nonneg (fun d _ => inv_nonneg.mpr (geom_pos G d).le)
  have hM : (M.card : ℝ) = 2 * k := by simp [M, Fintype.card_prod]
  have hsum : A + B = 2 * randic G := by
    have hsplit := sum_sdiff (subset_univ M) (f := fun d => (geometricMean G d)⁻¹)
    unfold randic
    dsimp [A, B, S]
    linarith
  have hpart : (S.card : ℝ) + (M.card : ℝ) = 2 * m := by
    have hc := card_sdiff_add_card_eq_card (subset_univ M)
    have hc' : (S.card : ℝ) + (M.card : ℝ) = (Fintype.card G.Dart : ℝ) := by
      exact_mod_cast (by simpa [S] using hc : S.card + M.card = Fintype.card G.Dart)
    exact hc'.trans (size_of_darts G)
  have hk : (k : ℝ) ≤ m := by
    have hS : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hcard : (S.card : ℝ) = 2 * (m - k) := by linarith
  have hfInj : Set.InjOn first (M : Set G.Dart) := by
    intro a ha b hb h
    obtain ⟨p, -, rfl⟩ := mem_map.mp (mem_coe.mp ha)
    obtain ⟨q, -, rfl⟩ := mem_map.mp (mem_coe.mp hb)
    exact congrArg make (hinj h)
  have hfstsum : (∑ d ∈ M, (G.degree d.fst : ℝ)) ≤ 2 * m := by
    rw [← total_degree G]
    calc
      _ = ∑ v ∈ M.image first, (G.degree v : ℝ) := (sum_image hfInj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hflip (p : Bool × Fin k) : make (!p.1, p.2) = (make p).symm := by
    rcases p with ⟨b, i⟩; cases b <;> rfl
  have hrev (d : G.Dart) (hd : d ∈ M) : d.symm ∈ M := by
    obtain ⟨p, -, rfl⟩ := mem_map.mp hd
    exact mem_map.mpr ⟨(!p.1, p.2), mem_univ _, hflip p⟩
  have hsum_snd : (∑ d ∈ M, (G.degree d.snd : ℝ)) =
      ∑ d ∈ M, (G.degree d.fst : ℝ) := by
    apply sum_bij (fun d _ => d.symm)
    · exact hrev
    · intro a _ b _ h
      simpa using congrArg Dart.symm h
    · intro b hb
      exact ⟨b.symm, hrev b hb, by simp⟩
    · intro a _
      rfl
  have hgeom : (∑ d ∈ M, geometricMean G d) ≤ 2 * m := by
    have hterm (d : G.Dart) :
        2 * geometricMean G d ≤ (G.degree d.fst : ℝ) + G.degree d.snd :=
      two_mul_le_add_of_sq_le_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Real.sq_sqrt (prod_pos G d).le).le
    have h := sum_le_sum fun d (_ : d ∈ M) => hterm d
    rw [← mul_sum, sum_add_distrib, hsum_snd] at h
    linarith
  have hmA : (k : ℝ) ^ 2 ≤ m * A / 2 := by
    have hc := reciprocal_cauchy G M
    change (M.card : ℝ) ^ 2 ≤ _ * A at hc
    rw [hM] at hc
    exact (show (k : ℝ) ^ 2 ≤ m * A / 2 by
      nlinarith only [hc.trans (mul_le_mul_of_nonneg_right hgeom hA)])
  let z := Real.sqrt ((m - k) / 2)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z ^ 2 = (m - k) / 2 := Real.sq_sqrt (by linarith)
  have hz4 : (S.card : ℝ) = (2 * z) ^ 2 := by
    rw [hcard, mul_pow, hz2]
    ring
  have hzS : Real.sqrt (S.card : ℝ) = 2 * z := by
    rw [hz4, Real.sqrt_sq (by positivity)]
  have hmB : 2 * z ^ 3 ≤ m * B / 2 := by
    have h := residual_bound G S
    change (S.card : ℝ) * Real.sqrt (S.card : ℝ) ≤ (2 * m) * B at h
    rw [hzS, hz4] at h
    nlinarith only [h]
  have hmain : (k : ℝ)^2 + 2 * z^3 ≤ m * randic G := by
    nlinarith only [hmA, hmB, congrArg (m * ·) hsum]
  have hsmall := uniform_weight_bound G (univ : Finset G.Dart)
  rw [card_univ, size_of_darts] at hsmall
  have hsmall' : 2 * m ≤ (m + 1) * randic G := by
    dsimp [randic, m]
    nlinarith only [hsmall]
  refine ⟨hk, hmain, hsmall', ?_⟩
  intro hm hk2
  change m = 3 at hm
  have hs := uniform_weight_bound G S
  change 2 * (S.card : ℝ) ≤ (m + 1) * B at hs
  rw [hcard, hm, hk2] at hs
  rw [hm, hk2] at hmA
  norm_num at hs hmA
  linarith

private theorem tangent_bound {k m r p : ℝ} (hm : 0 < m) (hkm : k ≤ m) (hp : 0 ≤ p)
    (hbase : k ^ 2 + 2 * (Real.sqrt ((m - k) / 2)) ^ 3 ≤ m * r)
    (ht : k * p + (8 / 27 : ℝ) * p ^ 3 ≤ k ^ 2) :
    p ≤ r := by
  let z := Real.sqrt ((m - k) / 2)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : 2 * z ^ 2 = m - k := by
    have h₁ : z ^ 2 = (m - k) / 2 := Real.sq_sqrt (by linarith)
    linarith
  have hpos : 0 ≤ 2 * (z - 2 * p / 3) ^ 2 * (z + p / 3) := by positivity
  have hpoly : 2 * p * z ^ 2 ≤ 2 * z ^ 3 + (8 / 27 : ℝ) * p ^ 3 := by
    nlinarith only [hpos]
  have hmul : p * m ≤ m * r := by
    nlinarith only [hbase, ht, hpoly, congrArg (p * ·) hz2]
  exact le_of_mul_le_mul_right (mul_comm m r ▸ hmul) hm

private theorem cube_rpow (x : ℝ) (hx : 0 ≤ x) (a : ℝ) :
    (x ^ a) ^ (3 : ℕ) = x ^ (a * 3 : ℝ) := by
  rw [Real.rpow_mul hx, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

omit [DecidableEq V] in
private theorem randic_nonneg : 0 ≤ randic G := by
  exact div_nonneg (sum_nonneg fun d _ => inv_nonneg.mpr (geom_pos G d).le) (by norm_num)

/-- A uniform lower bound with leading coefficient 3/2. -/
theorem asymptotic_bound {k : ℕ} (M : IndexedMatching G k) :
    (3 / 2 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) - (3 / 4 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) ≤ randic G := by
  by_cases hzero : k = 0
  · subst k
    simpa [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using randic_nonneg G
  obtain ⟨hkm, hb, _, _⟩ := matching_and_residual G M
  let m : ℝ := G.edgeFinset.card
  let x := (k : ℝ) ^ (1 / 3 : ℝ)
  let p := (3 / 2 : ℝ) * x ^ 2 - (3 / 4 : ℝ) * x
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx3 : x ^ 3 = (k : ℝ) := by
    dsimp [x]
    rw [cube_rpow _ (Nat.cast_nonneg _), show (1 / 3 : ℝ) * 3 = 1 by norm_num,
      Real.rpow_one]
  have hx1 : 1 ≤ x := by
    apply (pow_le_pow_iff_left₀ zero_le_one hx (by decide : (3:ℕ) ≠ 0)).mp
    simpa [hx3] using hk
  have hp : 0 ≤ p := by
    have h := mul_nonneg hx (show 0 ≤ (3 / 2 : ℝ) * x - 3 / 4 by linarith)
    dsimp [p]
    nlinarith only [h]
  have htEq : (k : ℝ) ^ 2 - k * p - (8 / 27 : ℝ) * p ^ 3 = (k : ℝ) / 8 := by
    rw [← hx3]
    dsimp only [p]
    ring
  have htarget : p ≤ randic G := tangent_bound (by linarith : 0 < m) hkm hp hb
    (by linarith [htEq, show 0 ≤ (k : ℝ) / 8 by positivity])
  have hsq : x ^ 2 = (k : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (1/3 : ℝ) 2]
    norm_num
  simpa only [p, hsq] using htarget

/-- The constant 1 works for every finite graph and is sharp at a single edge. -/
theorem sharp_constant {k : ℕ} (M : IndexedMatching G k) :
    (k : ℝ) ^ (2 / 3 : ℝ) ≤ randic G := by
  obtain ⟨hkm, hb, hu, hthree⟩ := matching_and_residual G M
  let m : ℝ := G.edgeFinset.card
  let x := (k : ℝ) ^ (1 / 3 : ℝ)
  let p := (k : ℝ) ^ (2 / 3 : ℝ)
  have hr : 0 ≤ randic G := randic_nonneg G
  have hp : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp3 : p ^ 3 = (k : ℝ) ^ 2 := by
    dsimp [p]
    rw [cube_rpow _ (Nat.cast_nonneg _), show (2/3 : ℝ) * 3 = ((2:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx3 : x ^ 3 = (k : ℝ) := by
    dsimp [x]
    rw [cube_rpow _ (Nat.cast_nonneg _), show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
  have hsq : x ^ 2 = p := by
    dsimp only [x, p]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (1/3 : ℝ) 2]
    norm_num
  change p ≤ randic G
  by_cases hbig : 3 ≤ k
  · have hc : (3 : ℝ) ≤ k := by exact_mod_cast hbig
    have hx' : (27 / 19 : ℝ) ≤ x := by
      apply (pow_le_pow_iff_left₀ (by norm_num : 0 ≤ (27 / 19 : ℝ)) hx
        (by decide : (3:ℕ) ≠ 0)).mp
      rw [hx3]
      exact (by norm_num : (27 / 19 : ℝ) ^ 3 ≤ 3).trans hc
    have htmp := mul_nonneg (by positivity : 0 ≤ x ^ 5)
      (show 0 ≤ (19/27 : ℝ) * x - 1 by linarith)
    have ht : (k : ℝ) * p + (8/27 : ℝ) * p ^ 3 ≤ (k : ℝ) ^ 2 := by
      rw [← hx3, ← hsq]
      nlinarith only [htmp]
    exact tangent_bound (by linarith : 0 < m) hkm hp hb ht
  apply (pow_le_pow_iff_left₀ hp hr (by decide : (3:ℕ) ≠ 0)).mp
  rw [hp3]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hunit : 1 ≤ m → 1 ≤ randic G := by
    intro hm
    by_contra! hbad
    have lt := mul_lt_mul_of_pos_left hbad (show 0 < m + 1 by linarith)
    change 2 * m ≤ (m + 1) * randic G at hu
    linarith
  rcases hk_cases with hk0 | hk1 | hk2
  · simp [hk0, pow_nonneg hr]
  · have hm : 1 ≤ m := by
      change (k : ℝ) ≤ m at hkm
      rw [hk1] at hkm
      exact_mod_cast hkm
    rw [hk1]
    norm_num
    exact one_le_pow₀ (hunit hm)
  · rw [hk2]
    norm_num
    suffices hval : (8 / 5 : ℝ) ≤ randic G by
      exact (by norm_num : (4 : ℝ) ≤ (8 / 5 : ℝ) ^ 3).trans
        (pow_le_pow_left₀ (by norm_num) hval _)
    by_cases hm : (4 : ℝ) ≤ m
    · by_contra! hbad
      have lt := mul_lt_mul_of_pos_left hbad (show 0 < m + 1 by linarith)
      change 2 * m ≤ (m + 1) * randic G at hu
      linarith
    · have mk : 2 ≤ G.edgeFinset.card := by
        rw [hk2] at hkm
        exact_mod_cast hkm
      have ml : G.edgeFinset.card < 4 := by
        have hm' := lt_of_not_ge hm
        change (G.edgeFinset.card : ℝ) < 4 at hm'
        exact_mod_cast hm'
      have mc : G.edgeFinset.card = 2 ∨ G.edgeFinset.card = 3 := by omega
      have hc : m = 2 ∨ m = 3 := by
        rcases mc with ha | ha
        · left
          change (G.edgeFinset.card : ℝ) = 2
          exact_mod_cast ha
        · right
          change (G.edgeFinset.card : ℝ) = 3
          exact_mod_cast ha
      rcases hc with hm2 | hm3
      · change (k : ℝ)^2 + 2 * (Real.sqrt ((m - k) / 2)) ^ 3 ≤ m * randic G at hb
        rw [hk2, hm2] at hb
        norm_num at hb
        linarith
      · exact (by norm_num : (8/5 : ℝ) ≤ 11/6).trans (hthree hm3 hk2)

end RandicMatching

#print axioms RandicMatching.sharp_constant
#print axioms RandicMatching.asymptotic_bound
