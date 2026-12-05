module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15207.TypeICyclic
public import Papers.arxiv_2511_15207.TypeIExtendedCyclic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Duality

/-!
# Binary and Ternary Golay Generalized Repetition Code Examples (Examples 1 and 4)

Explicit parameters, 179-orbit decomposition of the binary `[23, 12, 7]_2` cyclic Golay code,
and exact sub-block distance hierarchies of Type-I regular GRCs built from the binary
`[23, 12, 7]_2` and ternary `[11, 6, 5]_3` cyclic Golay codes and their `[24, 12, 8]_2` and
`[12, 6, 6]_3` parity extensions (`arXiv:2511.15207v1`, Examples 1 and 4).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2511_15207

private lemma eq_sum_shift_basis_extendWord {F : Type*} [Field F] {n k : ℕ} [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1) (hk : h.natDegree = k) (gC : ℕ → F)
    (hgC : ∀ m : ℕ, g.coeff m = gC m) {ev : F} (hev_g : -g.eval 1 = ev)
    {v : Fin (n + 1) → F} (hv : v ∈ extendedCode (TauCeti.cyclicCodeOfGenPoly n g)) :
    let eb : Fin k → Fin (n + 1) → F := fun s j ↦
      if j.1 = n then ev else if s.1 ≤ j.1 then gC (j.1 - s.1) else 0
    ∃ u : Fin k → F, v = ∑ s : Fin k, u s • eb s := by
  intro eb; obtain ⟨_, _, _⟩ := finrank_cyclicCode_mul hgh
  have hg0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨h, hgh.symm⟩
  let c : Fin n → F := fun i ↦ v i.castSucc; obtain ⟨hc, hv_last⟩ := mem_extendedCode.mp hv
  obtain ⟨a, ha_eq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hc
  have ha_poly : a = ∑ s : Fin k, C (a.coeff s.1) * X ^ s.1 := by
    rcases eq_or_ne a 0 with rfl | ha0; · simp
    have hlt := TauCeti.natDegree_codewordToPoly_lt c; rw [ha_eq, natDegree_mul hg0 ha0] at hlt
    exact (Polynomial.as_sum_range_C_mul_X_pow' a (by omega)).trans
      (Fin.sum_univ_eq_sum_range (fun i ↦ C (a.coeff i) * X ^ i) k).symm
  refine ⟨fun s ↦ a.coeff s.1, funext (Fin.lastCases ?_ fun i ↦ ?_)⟩
  · have hsum_c : ∑ i : Fin n, c i = g.eval 1 * ∑ s : Fin k, a.coeff s.1 := by
      have hev := TauCeti.eval_codewordToPoly c 1; simp only [one_pow, mul_one] at hev
      rw [← hev, ha_eq, eval_mul]; congr 1; conv_lhs => rw [ha_poly]
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    rw [Finset.sum_apply]; simp only [eb, Pi.smul_apply, smul_eq_mul, Fin.val_last, ↓reduceIte]
    change v (Fin.last n) = _; rw [hv_last, hsum_c, ← neg_mul, hev_g, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · rw [Finset.sum_apply]; simp only [eb, Pi.smul_apply, smul_eq_mul, Fin.val_castSucc,
      ite_eq_right_iff.mpr fun h ↦ absurd h i.2.ne]
    change c i = _; rw [← TauCeti.coeff_codewordToPoly c i, ha_eq]
    conv_lhs => rw [ha_poly, Finset.mul_sum, finsetSum_coeff]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [← mul_assoc, mul_comm g (C (a.coeff s.1)), mul_assoc, coeff_C_mul, coeff_mul_X_pow', hgC]

private lemma sum_range_eq_list_map_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with | zero => rfl | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

private def checkOrthoList {R : Type*} [Ring R] [DecidableEq R] (k N : ℕ) (eb : ℕ → ℕ → R) :
    Bool := (List.range k).all fun s ↦ (List.range k).all fun t ↦
  decide (((List.range N).map fun j ↦ eb s j * eb t j).sum = 0)

private def checkWt4List {R : Type*} [Zero R] [DecidableEq R] (k N : ℕ) (eb : ℕ → ℕ → R) : Bool :=
  (List.range k).all fun s ↦
    decide (((List.range N).map fun j ↦ if eb s j ≠ 0 then 1 else 0).sum % 4 = 0)

private lemma ortho_of_checkOrthoList {R : Type*} [Ring R] [DecidableEq R] {k N : ℕ}
    {eb : ℕ → ℕ → R} (h : checkOrthoList k N eb = true) (s t : Fin k) :
    ∑ j : Fin N, eb s.1 j.1 * eb t.1 j.1 = 0 := by
  rw [Fin.sum_univ_eq_sum_range (n := N) (fun j ↦ eb s.1 j * eb t.1 j), sum_range_eq_list_map_sum]
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h s.1 (List.mem_range.mpr s.2)) t.1 (List.mem_range.mpr t.2))

private lemma dvd_three_hammingNorm_of_ortho {k N : ℕ} {ebNat : ℕ → ℕ → ZMod 3}
    (hchk : checkOrthoList k N ebNat = true) (u : Fin k → ZMod 3) :
    3 ∣ hammingNorm (∑ s : Fin k, u s • (fun j : Fin N ↦ ebNat s.1 j.1)) := by
  let eb : Fin k → Fin N → ZMod 3 := fun s j ↦ ebNat s.1 j.1; let v := ∑ s : Fin k, u s • eb s
  have hcast : ((hammingNorm v : ℕ) : ZMod 3) = ∑ j : Fin N, v j * v j := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by generalize v j = x; fin_cases x <;> rfl
  have hzero : ∑ j : Fin N, v j * v j = 0 := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [show ∑ j : Fin N, u s * eb s j * (u t * eb t j) =
      u s * u t * ∑ j : Fin N, eb s j * eb t j by rw [Finset.mul_sum]; congr 1; ext; ring,
      ortho_of_checkOrthoList hchk s t, mul_zero]
  exact (ZMod.natCast_eq_zero_iff (hammingNorm v) 3).mp (hcast.trans hzero)

private def zmod2Lift4 (x : ZMod 2) : ZMod 4 := if x = 0 then 0 else 1
private def zmod2Mul2 : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := rfl; map_add' x y := by fin_cases x <;> fin_cases y <;> rfl

private lemma dvd_four_hammingNorm_of_doublyEven {k N : ℕ} {ebNat : ℕ → ℕ → ZMod 2}
    (hwt_chk : checkWt4List k N ebNat = true) (hort_chk : checkOrthoList k N ebNat = true)
    (u : Fin k → ZMod 2) :
    4 ∣ hammingNorm (∑ s : Fin k, u s • (fun j : Fin N ↦ ebNat s.1 j.1)) := by
  let eb : Fin k → Fin N → ZMod 2 := fun s j ↦ ebNat s.1 j.1
  have hwt : ∀ s : Fin k, 4 ∣ hammingNorm (eb s) := fun s ↦ by
    rw [hammingNorm, Finset.card_filter, Fin.sum_univ_eq_sum_range (n := N)
      (fun j ↦ if ebNat s.1 j ≠ 0 then 1 else 0), sum_range_eq_list_map_sum]
    exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true
      (List.all_eq_true.mp hwt_chk s.1 (List.mem_range.mpr s.2)))
  have hcast4 : ∀ w : Fin N → ZMod 2, ((hammingNorm w : ℕ) : ZMod 4) =
      ∑ j : Fin N, zmod2Lift4 (w j) := fun w ↦ by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by generalize w j = x; fin_cases x <;> rfl
  have hadd4 : ∀ x y : ZMod 2, zmod2Lift4 (x + y) =
      zmod2Lift4 x + zmod2Lift4 y - zmod2Mul2 (x * y) := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> rfl
  have hstep : ∀ S : Finset (Fin k), (∑ j : Fin N, zmod2Lift4 ((∑ s ∈ S, u s • eb s) j) = 0) ∧
      (∀ t : Fin k, ∑ j : Fin N, (∑ s ∈ S, u s • eb s) j * eb t j = 0) := fun S ↦ by
    induction S using Finset.induction with
    | empty => simp [zmod2Lift4]
    | insert s₀ S hs₀ ih =>
      refine ⟨?_, fun t ↦ ?_⟩
      · let w₀ := u s₀ • eb s₀; let wS := ∑ s ∈ S, u s • eb s
        have hw₀ : ∑ j : Fin N, zmod2Lift4 (w₀ j) = 0 := by
          rcases (by generalize u s₀ = x; fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl] :
            u s₀ = 0 ∨ u s₀ = 1) with h | h
          · simp [w₀, h, zmod2Lift4]
          · simpa [w₀, h, ← hcast4] using (ZMod.natCast_eq_zero_iff _ 4).mpr (hwt s₀)
        have hcross : ∑ j : Fin N, w₀ j * wS j = 0 := by
          simp_rw [show ∀ j, w₀ j * wS j = u s₀ * (wS j * eb s₀ j) from fun j ↦ by
            dsimp only [w₀]; rw [Pi.smul_apply, smul_eq_mul]; ring]
          rw [← Finset.mul_sum, ih.2 s₀, mul_zero]
        have hsadd : ∑ j : Fin N, zmod2Lift4 ((∑ s ∈ insert s₀ S, u s • eb s) j) =
            ∑ j : Fin N, zmod2Lift4 (w₀ j) + ∑ j : Fin N, zmod2Lift4 (wS j) -
              zmod2Mul2 (∑ j : Fin N, w₀ j * wS j) := by
          simp_rw [Finset.sum_insert hs₀, Pi.add_apply, hadd4, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, map_sum]; rfl
        rw [hsadd, hw₀, ih.1, hcross, map_zero]; ring
      · simp_rw [Finset.sum_insert hs₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          mul_assoc]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ortho_of_checkOrthoList hort_chk s₀ t,
          ih.2 t]; ring
  exact (ZMod.natCast_eq_zero_iff _ 4).mp ((hcast4 _).trans (hstep Finset.univ).1)

private lemma hammingMinDist_and_extended_eq_of_ge {F : Type*} [Field F] [DecidableEq F]
    {n d : ℕ} {C₀ : TauCeti.LinearCode F (Fin n)} {c₀ : Fin n → F} (hc₀ : c₀ ∈ C₀) (hc₀_ne : c₀ ≠ 0)
    (hc₀_wt : hammingNorm c₀ = d) (hc₀_sum : ∑ i, c₀ i ≠ 0)
    (hge : ∀ c ∈ C₀, c ≠ 0 → d + 1 ≤ hammingNorm (extendWord c)) :
    (C₀ : Set (Fin n → F)).hammingMinDist = d ∧
      (extendedCode C₀ : Set (Fin (n + 1) → F)).hammingMinDist = d + 1 := by
  have hec₀ := extendWord_mem_extendedCode hc₀
  have hec₀_ne : extendWord c₀ ≠ 0 :=
    fun h0 ↦ hc₀_ne (funext fun i ↦ by simpa using congrFun h0 i.castSucc)
  refine ⟨le_antisymm ((Set.hammingMinDist_le_hammingNorm C₀.zero_mem hc₀ hc₀_ne).trans_eq hc₀_wt)
    ?_, le_antisymm ((Set.hammingMinDist_le_hammingNorm (extendedCode C₀).zero_mem hec₀
      hec₀_ne).trans_eq (by rw [hammingNorm_extendWord, hc₀_wt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc₀_sum])) ?_⟩
  · rw [Set.le_hammingMinDist_iff ⟨0, C₀.zero_mem, c₀, hc₀, hc₀_ne.symm⟩]; intro x₁ hx₁ x₂ hx₂ hne
    have h := hge (x₁ - x₂) (C₀.sub_mem hx₁ hx₂) (sub_ne_zero.mpr hne)
    rw [hammingNorm_extendWord] at h
    rw [show hammingDist x₁ x₂ = hammingNorm (x₁ - x₂) by
      simp [hammingDist, hammingNorm, sub_ne_zero]]; split_ifs at h <;> omega
  · rw [Set.le_hammingMinDist_iff ⟨0, (extendedCode C₀).zero_mem, extendWord c₀, hec₀,
      hec₀_ne.symm⟩]; intro x₁ hx₁ x₂ hx₂ hne
    have hd := (extendedCode C₀).sub_mem hx₁ hx₂; let cd : Fin n → F := fun i ↦ (x₁ - x₂) i.castSucc
    have hd_eq : x₁ - x₂ = extendWord cd := funext (Fin.lastCases
      ((mem_extendedCode.mp hd).2.trans (extendWord_last cd).symm) (fun _ ↦ by simp [cd]))
    have h0e : extendWord (0 : Fin n → F) = 0 := funext (Fin.lastCases
      (by rw [extendWord_last]; simp) (fun _ ↦ by rw [extendWord_castSucc]; rfl))
    have hcd_ne : cd ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hne (by rw [hd_eq, h0, h0e])
    rw [show hammingDist x₁ x₂ = hammingNorm (extendWord cd) by
      rw [← hd_eq]; simp [hammingDist, hammingNorm, sub_ne_zero]]
    exact hge cd (mem_extendedCode.mp hd).1 hcd_ne

/-- Generator polynomial $g_1(x) = x^{11} + x^9 + x^7 + x^6 + x^5 + x + 1$ of the binary
`[23, 12, 7]_2` cyclic Golay code. -/
noncomputable def golayBinGenPoly : (ZMod 2)[X] := X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X + 1
/-- Definitional expansion of `golayBinGenPoly`. -/
theorem golayBinGenPoly_def :
    golayBinGenPoly = (X ^ 11 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X + 1 : (ZMod 2)[X]) := by rfl

/-- Parity-check polynomial $h_1(x) = (x - 1)(x^{11} + x^{10} + x^6 + x^5 + x^4 + x^2 + 1)$ of the
binary `[23, 12, 7]_2` cyclic Golay code. -/
noncomputable def golayBinCheckPoly : (ZMod 2)[X] :=
  (X - 1) * (X ^ 11 + X ^ 10 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + 1)
/-- Definitional expansion of `golayBinCheckPoly`. -/
theorem golayBinCheckPoly_def : golayBinCheckPoly =
    ((X - 1) * (X ^ 11 + X ^ 10 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + 1) : (ZMod 2)[X]) := by rfl

/-- Generator polynomial $g_2(x) = x^5 + 2 x^3 + x^2 + 2 x + 2$ of the ternary `[11, 6, 5]_3`
cyclic Golay code. -/
noncomputable def golayTernGenPoly : (ZMod 3)[X] := X ^ 5 + 2 * X ^ 3 + X ^ 2 + 2 * X + 2
/-- Definitional expansion of `golayTernGenPoly`. -/
theorem golayTernGenPoly_def :
    golayTernGenPoly = (X ^ 5 + 2 * X ^ 3 + X ^ 2 + 2 * X + 2 : (ZMod 3)[X]) := by rfl

/-- Parity-check polynomial $h_2(x) = (x - 1)(x^5 + x^4 + 2 x^3 + x^2 + 2)$ of the ternary
`[11, 6, 5]_3` cyclic Golay code. -/
noncomputable def golayTernCheckPoly : (ZMod 3)[X] :=
  (X - 1) * (X ^ 5 + X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2)
/-- Definitional expansion of `golayTernCheckPoly`. -/
theorem golayTernCheckPoly_def : golayTernCheckPoly =
    ((X - 1) * (X ^ 5 + X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2) : (ZMod 3)[X]) := by rfl

/-! ### Binary Golay `179`-Orbit Decomposition -/

section GolayOrbitAPI

/-- Generator polynomial mask `X^11 + X^9 + X^7 + X^6 + X^5 + X + 1` of the binary Golay code. -/
@[expose] def golayG1Mask : ℕ := 2787
/-- Definitional expansion of `golayG1Mask`. -/
theorem golayG1Mask_def : golayG1Mask = 2787 := rfl

/-- Irreducible parity-check factor mask `X^11 + X^10 + X^6 + X^5 + X^4 + X^2 + 1`. -/
@[expose] def golayQ1Mask : ℕ := 3189
/-- Definitional expansion of `golayQ1Mask`. -/
theorem golayQ1Mask_def : golayQ1Mask = 3189 := rfl

/-- All-ones `23`-bit mask `(1 <<< 23) - 1 = 8388607`. -/
@[expose] def golayAllOnesMask : ℕ := 8388607
/-- Definitional expansion of `golayAllOnesMask`. -/
theorem golayAllOnesMask_def : golayAllOnesMask = 8388607 := rfl

/-- `89` nonzero `11`-bit cyclic-orbit representatives modulo `q₁` under `golayStepQ1`. -/
@[expose] def golayQ1Reps : List ℕ :=
  [435, 3, 5, 629, 9, 149, 337, 15, 17, 843, 99, 23, 225, 27, 29, 753, 33, 581, 75, 39, 43, 45, 53,
   51, 119, 57, 311, 393, 63, 65, 195, 71, 377, 77, 423, 389, 83, 85, 955, 89, 187, 101, 105, 277,
   387, 111, 519, 363, 125, 917, 129, 263, 207, 135, 189, 139, 845, 267, 219, 413, 163, 303, 411,
   175, 177, 183, 215, 201, 209, 257, 231, 717, 235, 237, 249, 497, 401, 269, 365, 305, 619, 315,
   317, 627, 503, 371, 509, 537, 467]

/-- Definitional expansion of `golayQ1Reps`. -/
theorem golayQ1Reps_def : golayQ1Reps =
    [435, 3, 5, 629, 9, 149, 337, 15, 17, 843, 99, 23, 225, 27, 29, 753, 33, 581, 75, 39, 43, 45,
     53, 51, 119, 57, 311, 393, 63, 65, 195, 71, 377, 77, 423, 389, 83, 85, 955, 89, 187, 101, 105,
     277, 387, 111, 519, 363, 125, 917, 129, 263, 207, 135, 189, 139, 845, 267, 219, 413, 163, 303,
     411, 175, 177, 183, 215, 201, 209, 257, 231, 717, 235, 237, 249, 497, 401, 269, 365, 305, 619,
     315, 317, 627, 503, 371, 509, 537, 467] := rfl

/-- Left cyclic bit-rotation of a `23`-bit mask by `s % 23` positions, corresponding to
multiplying the polynomial by `X ^ s` modulo `X ^ 23 - 1`. -/
@[expose] def golayRot23 (x s : ℕ) : ℕ :=
  let k := s % 23; let y := x % 8388608
  if k = 0 then y else ((y * 2 ^ k) % 8388608) ||| (y / 2 ^ (23 - k))
/-- Definitional expansion of `golayRot23`. -/
theorem golayRot23_def (x s : ℕ) : golayRot23 x s = let k := s % 23; let y := x % 8388608
    if k = 0 then y else ((y * 2 ^ k) % 8388608) ||| (y / 2 ^ (23 - k)) := rfl

/-- `4`-bit nibble popcount table lookup. -/
@[expose] def golayPop4 (n : ℕ) : ℕ := (0x4332322132212110 / 2 ^ (4 * (n % 16))) % 16
/-- Definitional expansion of `golayPop4`. -/
theorem golayPop4_def (n : ℕ) : golayPop4 n = (0x4332322132212110 / 2 ^ (4 * (n % 16))) % 16 := rfl

/-- `23`-bit popcount via `4`-bit nibble lookups `golayPop4`. -/
@[expose] def golayPop23 (x : ℕ) : ℕ := golayPop4 x + golayPop4 (x / 16) +
  golayPop4 (x / 256) + golayPop4 (x / 4096) + golayPop4 (x / 65536) + golayPop4 ((x / 1048576) % 8)
/-- Definitional expansion of `golayPop23`. -/
theorem golayPop23_def (x : ℕ) : golayPop23 x = golayPop4 x + golayPop4 (x / 16) +
    golayPop4 (x / 256) + golayPop4 (x / 4096) + golayPop4 (x / 65536) +
    golayPop4 ((x / 1048576) % 8) := rfl

/-- Decode a `23`-bit mask into a binary vector `Fin 23 → ZMod 2`. -/
@[expose] def golayMaskToWord (m : ℕ) : Fin 23 → ZMod 2 := fun i ↦ if m.testBit i.1 then 1 else 0
/-- Definitional expansion of `golayMaskToWord`. -/
theorem golayMaskToWord_def (m : ℕ) :
    golayMaskToWord m = fun i ↦ if m.testBit i.1 then 1 else 0 := rfl
/-- Pointwise evaluation of `golayMaskToWord`. -/
@[simp, grind =] theorem golayMaskToWord_apply (m : ℕ) (i : Fin 23) :
    golayMaskToWord m i = if m.testBit i.1 then 1 else 0 := rfl

/-- Multiplication by `X` modulo `q₁` on `11`-bit polynomials `0..2047`. -/
@[expose] def golayStepQ1 (r : ℕ) : ℕ :=
  let r2 := r * 2; if r2 < 2048 then r2 else r2 ^^^ 3189
/-- Definitional expansion of `golayStepQ1`. -/
theorem golayStepQ1_def (r : ℕ) :
    golayStepQ1 r = let r2 := r * 2; if r2 < 2048 then r2 else r2 ^^^ 3189 := rfl

/-- Compute the `23`-bit codeword mask of `(a * g₁) mod (X^23 - 1)` for `a < 4096`. -/
@[expose] def golayPolyMask (a : ℕ) : ℕ := (List.range 12).foldl
  (fun acc i ↦ if (a / 2 ^ i) % 2 = 1 then acc ^^^ (golayG1Mask * 2 ^ i) else acc) 0
/-- Definitional expansion of `golayPolyMask`. -/
theorem golayPolyMask_def (a : ℕ) : golayPolyMask a = (List.range 12).foldl
    (fun acc i ↦ if (a / 2 ^ i) % 2 = 1 then acc ^^^ (golayG1Mask * 2 ^ i) else acc) 0 := rfl

/-- `89` even-weight cyclic-orbit codeword masks of the binary Golay code. -/
@[expose] def golayEvenMasks89 : List ℕ := golayQ1Reps.map golayPolyMask
/-- Definitional expansion of `golayEvenMasks89`. -/
theorem golayEvenMasks89_def : golayEvenMasks89 = golayQ1Reps.map golayPolyMask := rfl

/-- `90` odd-weight cyclic-orbit codeword masks of the binary Golay code (`all_ones` plus the
complements of `golayEvenMasks89`). -/
@[expose] def golayOddMasks90 : List ℕ :=
  golayAllOnesMask :: golayEvenMasks89.map (· ^^^ golayAllOnesMask)
/-- Definitional expansion of `golayOddMasks90`. -/
theorem golayOddMasks90_def :
    golayOddMasks90 = golayAllOnesMask :: golayEvenMasks89.map (· ^^^ golayAllOnesMask) := rfl

/-- Complete list of `179` nonzero cyclic-orbit representatives of the binary Golay code. -/
@[expose] def golay179Masks : List ℕ := golayEvenMasks89 ++ golayOddMasks90
/-- Definitional expansion of `golay179Masks`. -/
theorem golay179Masks_def : golay179Masks = golayEvenMasks89 ++ golayOddMasks90 := rfl

private lemma testBit_eq_zero_of_lt23 {x j : ℕ} (hx : x < 2 ^ 23) (hj : 23 ≤ j) :
    x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj))

/-- Every `golayRot23 x s` is strictly less than `2 ^ 23`. -/
theorem golayRot23_lt (x s : ℕ) : golayRot23 x s < 2 ^ 23 := by
  rw [golayRot23_def]; dsimp only; have hy : x % 8388608 < 2 ^ 23 := Nat.mod_lt x (by decide)
  split_ifs
  exacts [hy, Nat.or_lt_two_pow (Nat.mod_lt _ (by decide))
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hy)]

/-- Bit `j < 23` of `golayRot23 x s` equals bit `(j + (23 - s % 23)) % 23` of `x`. -/
theorem testBit_golayRot23 (x s : ℕ) {j : ℕ} (hj : j < 23) :
    (golayRot23 x s).testBit j = x.testBit ((j + (23 - s % 23)) % 23) := by
  rw [golayRot23_def]; dsimp only; set k := s % 23; set y := x % 8388608
  have hk := Nat.mod_lt s (by decide : 0 < 23)
  have hy_lt : y < 2 ^ 23 := Nat.mod_lt x (by decide)
  have hy_bit : ∀ m < 23, y.testBit m = x.testBit m := fun m hm ↦ by
    dsimp only [y]; rw [show (8388608 : ℕ) = 2 ^ 23 by decide, Nat.testBit_mod_two_pow]; simp [hm]
  split_ifs with hk0
  · rw [hk0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]; exact hy_bit j hj
  · rw [Nat.testBit_or, show (8388608 : ℕ) = 2 ^ 23 by decide, Nat.testBit_mod_two_pow,
      ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_div_two_pow]
    rcases lt_or_ge j k with hjk | hkj
    · have hlt : j + (23 - k) < 23 := by omega
      simp [hj, show ¬ (j ≥ k) by omega, hy_bit _ hlt, Nat.mod_eq_of_lt hlt]
    · have hsub : j - k < 23 := by omega
      have hmod : (j + (23 - k)) % 23 = j - k := by
        rw [show j + (23 - k) = (j - k) + 23 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      simp [hj, hkj, testBit_eq_zero_of_lt23 hy_lt (by omega : 23 ≤ j + (23 - k)), hmod,
        hy_bit _ hsub]

/-- Composing two left cyclic rotations `golayRot23` adds their shift amounts. -/
theorem golayRot23_add (x s t : ℕ) : golayRot23 (golayRot23 x s) t = golayRot23 x (s + t) := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_; rcases lt_or_ge j 23 with hj | hj
  · rw [testBit_golayRot23 _ t hj, testBit_golayRot23 _ s (Nat.mod_lt _ (by decide)),
      testBit_golayRot23 x (s + t) hj, Nat.mod_add_mod]
    have := Nat.mod_lt s (by decide : 0 < 23); have := Nat.mod_lt t (by decide : 0 < 23)
    rw [show (j + (23 - t % 23) + (23 - s % 23)) % 23 = (j + (23 - (s + t) % 23)) % 23 by omega]
  · simp [testBit_eq_zero_of_lt23 (golayRot23_lt _ _) hj]

/-- `golayRot23` distributes over bitwise XOR. -/
theorem golayRot23_xor (x y s : ℕ) :
    golayRot23 (x ^^^ y) s = golayRot23 x s ^^^ golayRot23 y s := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_; rcases lt_or_ge j 23 with hj | hj
  · simp [testBit_golayRot23 _ s hj, Nat.testBit_xor]
  · rw [testBit_eq_zero_of_lt23 (golayRot23_lt _ _) hj,
      testBit_eq_zero_of_lt23 (Nat.xor_lt_two_pow (golayRot23_lt x s) (golayRot23_lt y s)) hj]

/-- `golayAllOnesMask` is fixed by `golayRot23`. -/
theorem golayRot23_allOnes (s : ℕ) : golayRot23 golayAllOnesMask s = golayAllOnesMask := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  have hall : ∀ m : ℕ, golayAllOnesMask.testBit m = decide (m < 23) := fun m ↦ by
    rw [golayAllOnesMask_def, show (8388607 : ℕ) = 2 ^ 23 - 1 by decide,
      Nat.testBit_two_pow_sub_one]
  rcases lt_or_ge j 23 with hj | hj
  · simp [testBit_golayRot23 _ s hj, hall, hj, Nat.mod_lt _ (by decide : 0 < 23)]
  · simp [testBit_eq_zero_of_lt23 (golayRot23_lt _ _) hj, hall, Nat.not_lt_of_ge hj]

/-- Decoding `golayRot23 x s` via `golayMaskToWord` gives `permAct (cyclicShiftPerm 23 ^ _)`. -/
theorem golayMaskToWord_golayRot23 (x s : ℕ) : golayMaskToWord (golayRot23 x s) =
    permAct (TauCeti.cyclicShiftPerm 23 ^ ((23 - s % 23) % 23)) (golayMaskToWord x) := by
  ext i; simp [testBit_golayRot23 x s i.2, permAct_apply, cyclicShiftPerm_pow_val]

/-- Cyclic shift action `permAct (cyclicShiftPerm 23 ^ s)` on `golayMaskToWord x`. -/
theorem permAct_cyclicShiftPerm_golayMaskToWord (x s : ℕ) :
    permAct (TauCeti.cyclicShiftPerm 23 ^ s) (golayMaskToWord x) =
      golayMaskToWord (golayRot23 x ((23 - s % 23) % 23)) := by
  ext i; rw [permAct_apply, golayMaskToWord_apply, cyclicShiftPerm_pow_val, golayMaskToWord_apply,
    testBit_golayRot23 _ _ i.2]
  have hi := i.2; rw [show (i.1 + (23 - (23 - s % 23) % 23 % 23)) % 23 = (i.1 + s) % 23 by omega]

/-- Left cyclic shift by `1` in `golayRot23` agrees with `TauCeti.cyclicShift`. -/
theorem golayMaskToWord_golayRot23_one (x : ℕ) :
    golayMaskToWord (golayRot23 x 1) = TauCeti.cyclicShift (ZMod 2) 23 (golayMaskToWord x) := by
  ext i; rw [golayMaskToWord_apply, testBit_golayRot23 x 1 i.2, TauCeti.cyclicShift_apply,
    golayMaskToWord_apply, TauCeti.cyclicShiftPerm_symm_apply_val]

/-- `golayMaskToWord (golayRot23 x s)` equals `polyToCodeword` of `X^s * codewordToPoly % (X^23-1)`.
-/
theorem golayMaskToWord_golayRot23_eq_polyToCodeword (x s : ℕ) :
    golayMaskToWord (golayRot23 x s) = TauCeti.polyToCodeword 23
      ((X ^ s * TauCeti.codewordToPoly (golayMaskToWord x)) % (X ^ 23 - 1)) := by
  have hshift : golayMaskToWord (golayRot23 x s) =
      (TauCeti.cyclicShift (ZMod 2) 23 ^ s) (golayMaskToWord x) := by
    induction s with
    | zero => ext i; simp [testBit_golayRot23 x 0 i.2, Nat.mod_eq_of_lt i.2]
    | succ s ih =>
      rw [pow_succ', mul_apply_eq_comp, ← ih, ← golayMaskToWord_golayRot23_one, golayRot23_add]
  have hmon : (X ^ 23 - 1 : (ZMod 2)[X]).Monic := by
    rw [← C_1]; exact monic_X_pow_sub_C 1 (by decide)
  have hmod := Polynomial.modByMonic_eq_of_dvd_sub hmon
    (codewordToPoly_cyclicShift_pow_dvd (golayMaskToWord x) s)
  have hdeg : (X ^ 23 - 1 : (ZMod 2)[X]).degree = ((23 : ℕ) : WithBot ℕ) := by
    simpa only [← C_1] using Polynomial.degree_X_pow_sub_C (by decide : 0 < 23) (1 : ZMod 2)
  rw [Polynomial.modByMonic_eq_mod _ hmon, Polynomial.modByMonic_eq_mod _ hmon,
    (Polynomial.mod_eq_self_iff hmon.ne_zero).mpr
      ((TauCeti.degree_codewordToPoly_lt _).trans_eq hdeg.symm)] at hmod
  rw [hshift, ← hmod, TauCeti.polyToCodeword_codewordToPoly]

/-- `golayPop23 x` equals the Hamming weight of `golayMaskToWord x`. -/
theorem golayPop23_eq_hammingNorm (x : ℕ) : golayPop23 x = hammingNorm (golayMaskToWord x) := by
  have h4 : ∀ n : Fin 16, golayPop4 n.1 =
      ∑ i : Fin 4, if (n.1 / 2 ^ i.1) % 2 = 1 then 1 else 0 := by decide
  have h4g : ∀ y : ℕ, golayPop4 y = ∑ i : Fin 4, if y.testBit i.1 then 1 else 0 := fun y ↦ by
    rw [show golayPop4 y = golayPop4 (y % 16) by simp [golayPop4_def],
      h4 ⟨y % 16, Nat.mod_lt y (by decide)⟩]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← show (y % 16).testBit i.1 = y.testBit i.1 from by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]; simp [i.2],
        Nat.testBit_eq_decide_div_mod_eq]; simp
  have hnib : ∀ k : ℕ, golayPop4 (x / 2 ^ (4 * k)) =
      ∑ i : Fin 4, if x.testBit (4 * k + i.1) then 1 else 0 := fun k ↦ by
    rw [h4g]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.testBit_div_two_pow, Nat.add_comm]
  have htop : golayPop4 ((x / 1048576) % 8) =
      ∑ i : Fin 3, if x.testBit (20 + i.1) then 1 else 0 := by
    have hb : ∀ j < 3, ((x / 1048576) % 8).testBit j = x.testBit (20 + j) := fun j hj ↦ by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.testBit_mod_two_pow,
        show (1048576 : ℕ) = 2 ^ 20 by decide, Nat.testBit_div_two_pow]; simp [hj, Nat.add_comm 20]
    rw [h4g, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
      Nat.testBit_lt_two_pow (show (x / 1048576) % 8 < 2 ^ 3 from Nat.mod_lt _ (by decide))]
  rw [golayPop23_def, hammingNorm, Finset.card_filter,
    show (∑ j : Fin 23, if golayMaskToWord x j ≠ 0 then 1 else 0) =
      ∑ j ∈ Finset.range 23, if x.testBit j then 1 else 0 from
      (Finset.sum_congr rfl fun j _ ↦ by simp).trans (Fin.sum_univ_eq_sum_range _ _),
    show golayPop4 x = golayPop4 (x / 2 ^ (4 * 0)) by simp,
    show (16 : ℕ) = 2 ^ (4 * 1) by decide, show (256 : ℕ) = 2 ^ (4 * 2) by decide,
    show (4096 : ℕ) = 2 ^ (4 * 3) by decide, show (65536 : ℕ) = 2 ^ (4 * 4) by decide,
    hnib 0, hnib 1, hnib 2, hnib 3, hnib 4, htop]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Finset.sum_range_succ,
    Finset.sum_range_zero]; dsimp; omega

/-- Coordinate sum of `golayMaskToWord x` equals `golayPop23 x` in `ZMod 2`. -/
theorem sum_golayMaskToWord (x : ℕ) :
    ∑ i : Fin 23, golayMaskToWord x i = (golayPop23 x : ZMod 2) := by
  rw [golayPop23_eq_hammingNorm, hammingNorm, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [golayMaskToWord_apply]; cases x.testBit i.1 <;> simp

private lemma golayMaskToWord_injective_of_lt {x y : ℕ} (hx : x < 2 ^ 23) (hy : y < 2 ^ 23)
    (h : golayMaskToWord x = golayMaskToWord y) : x = y := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_; rcases lt_or_ge j 23 with hj | hj
  · have hi := congrFun h ⟨j, hj⟩; simp only [golayMaskToWord_apply] at hi
    cases hbx : x.testBit j <;> cases hby : y.testBit j <;> simp_all
  · rw [testBit_eq_zero_of_lt23 hx hj, testBit_eq_zero_of_lt23 hy hj]
private lemma golayMaskToWord_xor (x y : ℕ) :
    golayMaskToWord (x ^^^ y) = golayMaskToWord x + golayMaskToWord y := by
  ext i; simp only [golayMaskToWord_apply, Pi.add_apply, Nat.testBit_xor]
  cases x.testBit i.1 <;> cases y.testBit i.1 <;> rfl
private lemma golayBinGenPoly_mul_checkPoly : golayBinGenPoly * golayBinCheckPoly = X ^ 23 - 1 := by
  obtain ⟨hz2, hz4, _⟩ := zmod2_poly_zero_of_even; exact sub_eq_zero.mp (by
    rw [golayBinGenPoly_def, golayBinCheckPoly_def]; ring_nf; simp [hz2, hz4])
private lemma golayBinGenPoly_coeff_eq (k : ℕ) :
    golayBinGenPoly.coeff k = if k < 12 ∧ golayG1Mask.testBit k then 1 else 0 := by
  have hg_deg : golayBinGenPoly.natDegree = 11 := by rw [golayBinGenPoly_def]; compute_degree!
  rcases lt_or_ge k 12 with hk | hk
  · interval_cases k <;> simp [golayBinGenPoly_def, golayG1Mask_def, coeff_X_pow, coeff_X,
      coeff_one, Nat.testBit_eq_decide_div_mod_eq]
  · rw [coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hk)]; simp [Nat.not_lt_of_ge hk]
private noncomputable def golayPolyOf12 (a : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range 12, if a.testBit i then X ^ i else 0
private lemma golayPolyMask_foldl_lt (a : ℕ) (l : List ℕ) (n acc : ℕ) (hacc : acc < 2 ^ n)
    (hl : ∀ i ∈ l, i + 12 ≤ n) : l.foldl (fun s i ↦
      if (a / 2 ^ i) % 2 = 1 then s ^^^ (golayG1Mask * 2 ^ i) else s) acc < 2 ^ n := by
  induction l generalizing acc with | nil => exact hacc | cons i r ih =>
    simp only [List.foldl_cons]; refine ih _ ?_ (fun j hj ↦ hl j (List.mem_cons_of_mem i hj))
    have hlt : golayG1Mask * 2 ^ i < 2 ^ n := calc
      golayG1Mask * 2 ^ i < 2 ^ 12 * 2 ^ i :=
        Nat.mul_lt_mul_of_pos_right (by decide : golayG1Mask < 2 ^ 12) (pow_pos (by decide) _)
      _ = 2 ^ (12 + i) := (pow_add 2 12 i).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by have := hl i List.mem_cons_self; omega)
    split_ifs; exacts [Nat.xor_lt_two_pow hacc hlt, hacc]

/-- Every `golayPolyMask a` fits in `23` bits (`< 2 ^ 23`). -/
theorem golayPolyMask_lt (a : ℕ) : golayPolyMask a < 2 ^ 23 :=
  golayPolyMask_foldl_lt a _ 23 0 (by decide) fun _ hi ↦ by have := List.mem_range.mp hi; omega

private lemma golayPolyMask_lt_22 {r : ℕ} (hr : r < 2048) : golayPolyMask r < 2 ^ 22 := by
  rw [golayPolyMask_def, show (12 : ℕ) = 11 + 1 from rfl, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  simp only [Nat.div_eq_of_lt (by omega : r < 2 ^ 11), Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]
  exact golayPolyMask_foldl_lt r _ 22 0 (by decide) fun _ hi ↦ by
    have := List.mem_range.mp hi; omega
private lemma codewordToPoly_golayMaskToWord_golayPolyMask (a : ℕ) :
    TauCeti.codewordToPoly (golayMaskToWord (golayPolyMask a)) =
      golayPolyOf12 a * golayBinGenPoly := by
  have hshift : ∀ i < 12, TauCeti.codewordToPoly (golayMaskToWord (golayG1Mask * 2 ^ i)) =
      X ^ i * golayBinGenPoly := fun i hi ↦ by
    ext m; rw [Polynomial.coeff_X_pow_mul', golayBinGenPoly_coeff_eq]
    rcases lt_or_ge m 23 with hm | hm
    · rw [TauCeti.coeff_codewordToPoly _ ⟨m, hm⟩, golayMaskToWord_apply, ← Nat.shiftLeft_eq,
        Nat.testBit_shiftLeft]
      by_cases him : i ≤ m
      · by_cases hsub : m - i < 12
        · simp [him, hsub]
        · have hf : golayG1Mask.testBit (m - i) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le
            (by decide : golayG1Mask < 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [him, hsub, hf]
      · simp [him]
    · rw [TauCeti.coeff_codewordToPoly_of_ge _ hm]; split_ifs <;> [omega; rfl; rfl]
  have hfold : ∀ (l : List ℕ) (acc : ℕ), (∀ i ∈ l, i < 12) →
      TauCeti.codewordToPoly (golayMaskToWord (l.foldl (fun s i ↦
        if (a / 2 ^ i) % 2 = 1 then s ^^^ (golayG1Mask * 2 ^ i) else s) acc)) =
      TauCeti.codewordToPoly (golayMaskToWord acc) +
        (l.map fun i ↦ if a.testBit i then X ^ i * golayBinGenPoly else 0).sum := fun l ↦ by
    induction l with | nil => simp | cons i r ih =>
      intro acc hlt; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ (fun j hj ↦ hlt j (List.mem_cons_of_mem i hj))]
      simp only [show ((a / 2 ^ i) % 2 = 1) ↔ a.testBit i = true by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]]
      cases a.testBit i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [zero_add]
      · rw [golayMaskToWord_xor, map_add, hshift i (hlt i List.mem_cons_self)]; ring
  rw [golayPolyMask_def, hfold (List.range 12) 0 (fun _ hi ↦ List.mem_range.mp hi),
    show golayMaskToWord 0 = 0 from by ext i; simp, map_zero, zero_add, golayPolyOf12,
    Finset.sum_mul, ← sum_range_eq_list_map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
private lemma golayPolyMask_xor (a b : ℕ) :
    golayPolyMask (a ^^^ b) = golayPolyMask a ^^^ golayPolyMask b := by
  have hab : golayPolyOf12 (a ^^^ b) = golayPolyOf12 a + golayPolyOf12 b := by
    ext k; simp only [golayPolyOf12, finsetSum_coeff, coeff_add]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.testBit_xor]; cases a.testBit i <;> cases b.testBit i <;>
        simp [CharTwo.add_self_eq_zero]
  exact golayMaskToWord_injective_of_lt (golayPolyMask_lt _)
    (Nat.xor_lt_two_pow (golayPolyMask_lt a) (golayPolyMask_lt b)) (TauCeti.codewordToPoly_injective
      (by simp only [golayMaskToWord_xor, map_add, codewordToPoly_golayMaskToWord_golayPolyMask,
        hab, add_mul]))

/-- `golayPolyMask golayQ1Mask` equals the all-ones mask `golayAllOnesMask`. -/
theorem golayPolyMask_golayQ1Mask : golayPolyMask golayQ1Mask = golayAllOnesMask := by decide

/-- Every `golayMaskToWord (golayPolyMask a)` belongs to the binary Golay code. -/
theorem golayPolyMask_mem_code (a : ℕ) :
    golayMaskToWord (golayPolyMask a) ∈ TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly := by
  rw [TauCeti.mem_cyclicCodeOfGenPoly, codewordToPoly_golayMaskToWord_golayPolyMask]
  exact dvd_mul_left _ _

/-- Each of the `89` masks in `golayEvenMasks89` decodes to a nonzero even-sum binary Golay
codeword. -/
theorem golayEvenMasks89_mem_code : ∀ m ∈ golayEvenMasks89,
    golayMaskToWord m ∈ TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly ∧
      ∑ i : Fin 23, golayMaskToWord m i = 0 ∧ golayMaskToWord m ≠ 0 := by
  have heven : (golayEvenMasks89.all fun m ↦
      decide (golayPop23 m % 2 = 0 ∧ 0 < golayPop23 m)) = true := by decide
  intro m hm; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
  have hchk := of_decide_eq_true (List.all_eq_true.mp heven _ hm)
  refine ⟨golayPolyMask_mem_code k, ?_, fun h0 ↦ ?_⟩
  · rw [sum_golayMaskToWord, ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hchk.1
  · have hn := golayPop23_eq_hammingNorm (golayPolyMask k); rw [h0, hammingNorm_zero] at hn; omega

/-- Each of the `90` masks in `golayOddMasks90` decodes to a nonzero odd-sum binary Golay
codeword. -/
theorem golayOddMasks90_mem_code : ∀ m ∈ golayOddMasks90,
    golayMaskToWord m ∈ TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly ∧
      ∑ i : Fin 23, golayMaskToWord m i ≠ 0 ∧ golayMaskToWord m ≠ 0 := by
  have hall_mem : golayMaskToWord golayAllOnesMask ∈
      TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly := by
    rw [← golayPolyMask_golayQ1Mask]; exact golayPolyMask_mem_code golayQ1Mask
  have hall_sum : ∑ i : Fin 23, golayMaskToWord golayAllOnesMask i ≠ 0 := by
    rw [sum_golayMaskToWord, show golayPop23 golayAllOnesMask = 23 by decide]; decide
  intro m hm; rw [golayOddMasks90_def, List.mem_cons] at hm; rcases hm with rfl | hm'
  · exact ⟨hall_mem, hall_sum, fun h0 ↦ hall_sum (by rw [h0]; simp)⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨he_mem, he_sum, _⟩ := golayEvenMasks89_mem_code e he; rw [golayMaskToWord_xor]
    refine ⟨Submodule.add_mem _ he_mem hall_mem, ?_, fun h0 ↦ hall_sum ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, he_sum, zero_add]; exact hall_sum
    · simpa only [Pi.add_apply, Finset.sum_add_distrib, he_sum, zero_add, Pi.zero_apply,
        Finset.sum_const_zero] using congrArg (∑ i : Fin 23, · i) h0

/-- Each of the `179` masks in `golay179Masks` decodes to a nonzero binary Golay codeword. -/
theorem golay179Masks_mem_code : ∀ m ∈ golay179Masks,
    golayMaskToWord m ∈ TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly ∧
      golayMaskToWord m ≠ 0 := fun m hm ↦ by
  rw [golay179Masks_def, List.mem_append] at hm; rcases hm with hm | hm
  · exact ⟨(golayEvenMasks89_mem_code m hm).1, (golayEvenMasks89_mem_code m hm).2.2⟩
  · exact ⟨(golayOddMasks90_mem_code m hm).1, (golayOddMasks90_mem_code m hm).2.2⟩

private lemma mod_bit11_lt_2048 {x : ℕ} (hx : x < 4096) :
    (if x.testBit 11 then x ^^^ 3189 else x) < 2048 := by
  refine Nat.lt_pow_two_of_testBit (n := 11) _ fun i hi ↦ ?_; split_ifs with h11
  · rw [Nat.testBit_xor]; rcases eq_or_lt_of_le hi with rfl | hi12
    · simp [h11, show (3189 : ℕ).testBit 11 = true by decide]
    · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hi12
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 3189 < 2 ^ 12) hle)]; rfl
  · rcases eq_or_lt_of_le hi with rfl | hi12
    · exact Bool.eq_false_iff.mpr h11
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hi12))
private lemma golayStepQ1_lt {r : ℕ} (hr : r < 2048) : golayStepQ1 r < 2048 := by
  rw [golayStepQ1_def]; dsimp only; split_ifs with hlt
  · exact hlt
  · have h11 : (r * 2).testBit 11 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
    simpa [h11] using mod_bit11_lt_2048 (by omega : r * 2 < 4096)
private lemma golayPolyMask_golayStepQ1 {r : ℕ} (hr : r < 2048) :
    golayPolyMask (golayStepQ1 r) = golayRot23 (golayPolyMask r) 1 ∨
      golayPolyMask (golayStepQ1 r) = golayRot23 (golayPolyMask r) 1 ^^^ golayAllOnesMask := by
  have h2r : golayPolyMask (r * 2) = golayRot23 (golayPolyMask r) 1 := by
    apply golayMaskToWord_injective_of_lt (golayPolyMask_lt _) (golayRot23_lt _ _)
    apply TauCeti.codewordToPoly_injective
    rw [codewordToPoly_golayMaskToWord_golayPolyMask, golayMaskToWord_golayRot23_one]
    have hlast : golayMaskToWord (golayPolyMask r) ⟨22, by decide⟩ = 0 := by
      rw [golayMaskToWord_apply, Nat.testBit_lt_two_pow (golayPolyMask_lt_22 hr)]; rfl
    have hcyc := TauCeti.codewordToPoly_cyclicShift (golayMaskToWord (golayPolyMask r))
    rw [show (⟨23 - 1, Nat.sub_lt (by decide : 0 < 23) Nat.one_pos⟩ : Fin 23) =
      ⟨22, by decide⟩ from rfl, hlast, map_zero, zero_mul, sub_zero] at hcyc
    rw [hcyc, codewordToPoly_golayMaskToWord_golayPolyMask, ← mul_assoc]; congr 1
    dsimp only [golayPolyOf12]
    rw [Finset.sum_range_succ', Nat.testBit_zero, show (r * 2) % 2 = 0 by omega]
    simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
    conv_rhs => rw [Finset.sum_range_succ, Nat.testBit_lt_two_pow (by omega : r < 2 ^ 11)]; simp
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Nat.shiftLeft_eq r 1, Nat.testBit_shiftLeft]
    simp only [ge_iff_le, Nat.le_add_left, decide_true, Nat.add_sub_cancel, Bool.true_and]
    split_ifs <;> simp [pow_succ']
  rw [golayStepQ1_def]; dsimp only; split_ifs with hlt
  exacts [Or.inl h2r, Or.inr (by rw [golayPolyMask_xor, h2r, ← golayQ1Mask_def,
    golayPolyMask_golayQ1Mask])]
private lemma golayPolyMask_iterate_golayStepQ1 {r : ℕ} (hr : r < 2048) (s : ℕ) :
    (golayStepQ1^[s]) r < 2048 ∧
      (golayPolyMask ((golayStepQ1^[s]) r) = golayRot23 (golayPolyMask r) s ∨
        golayPolyMask ((golayStepQ1^[s]) r) =
          golayRot23 (golayPolyMask r) s ^^^ golayAllOnesMask) := by
  induction s with
  | zero => exact ⟨hr, Or.inl (by
      rw [Function.iterate_zero_apply, golayRot23_def]; dsimp only
      rw [Nat.zero_mod, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        show (8388608 : ℕ) = 2 ^ 23 by decide, Nat.mod_eq_of_lt (golayPolyMask_lt r)])⟩
  | succ s ih =>
    obtain ⟨hlt_s, hor⟩ := ih; rw [Function.iterate_succ_apply']; refine ⟨golayStepQ1_lt hlt_s, ?_⟩
    rcases golayPolyMask_golayStepQ1 hlt_s with h1 | h1 <;> rcases hor with h2 | h2
    · left; rw [h1, h2, golayRot23_add]
    · right; rw [h1, h2, golayRot23_xor, golayRot23_add, golayRot23_allOnes]
    · right; rw [h1, h2, golayRot23_add]
    · left; rw [h1, h2, golayRot23_xor, golayRot23_add, golayRot23_allOnes,
        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
private def golayStepMask (acc cur : ℕ) : ℕ → ℕ
  | 0 => acc | n + 1 => golayStepMask (acc ||| (1 <<< cur)) (golayStepQ1 cur) n
private lemma testBit_golayStepMask {r : ℕ} : ∀ n acc cur,
    (golayStepMask acc cur n).testBit r = true →
    acc.testBit r = true ∨ ∃ s < n, (golayStepQ1^[s]) cur = r
  | 0, _, _, h => Or.inl h
  | n + 1, acc, cur, h => by
    rcases testBit_golayStepMask n _ _ h with h1 | ⟨s, hs, hreq⟩
    · rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq] at h1
      rcases h1 with hacc | rfl; exacts [Or.inl hacc, Or.inr ⟨0, Nat.zero_lt_succ n, rfl⟩]
    · exact Or.inr ⟨s + 1, Nat.succ_lt_succ hs, by rwa [Function.iterate_succ_apply]⟩
private def golayPairOr : List ℕ → List ℕ
  | a :: b :: rest => (a ||| b) :: golayPairOr rest | xs => xs
private lemma mem_golayPairOr {r : ℕ} : ∀ ls : List ℕ,
    (∃ w ∈ golayPairOr ls, w.testBit r = true) → (∃ w ∈ ls, w.testBit r = true)
  | [] => by rintro ⟨_, hw, _⟩; simp [golayPairOr] at hw
  | [_] => by rintro ⟨w, hw, h⟩; simp only [golayPairOr, List.mem_singleton] at hw
              exact ⟨w, by simp [hw], h⟩
  | a :: b :: rest => by
    rintro ⟨w, hw, h⟩; simp only [golayPairOr, List.mem_cons] at hw
    rcases hw with rfl | hrest
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with ha | hb; exacts [⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩]
    · obtain ⟨w', hw', h'⟩ := mem_golayPairOr rest ⟨w, hrest, h⟩
      exact ⟨w', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw'), h'⟩
private lemma exists_golayStepQ1_eq {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < 2048) :
    ∃ rep ∈ golayQ1Reps, ∃ s : ℕ, s < 23 ∧ (golayStepQ1^[s]) rep = r := by
  have hcov : Nat.iterate golayPairOr 7 (golayQ1Reps.map (fun rep ↦ golayStepMask 0 rep 23)) =
      [(1 <<< 2048) - 2] := by decide
  have hiter : ∀ (t : ℕ) (ls : List ℕ),
      (∃ w ∈ Nat.iterate golayPairOr t ls, w.testBit r = true) →
      ∃ w ∈ ls, w.testBit r = true := fun t ↦ by
    induction t with
    | zero => exact fun _ h ↦ h
    | succ t ih =>
      intro ls h; rw [Function.iterate_succ_apply'] at h; exact ih ls (mem_golayPairOr _ h)
  have hbit_gen : ∀ n : ℕ, 1 ≤ r → r ≤ n → ((1 <<< (n + 1)) - 2 : ℕ).testBit r = true := by
    intro n hr1_n hr_n
    rw [Nat.shiftLeft_eq, one_mul,
      show (2 ^ (n + 1) - 2 : ℕ) = (2 ^ n - 1) * 2 ^ 1 by
        rw [pow_one, Nat.sub_mul, one_mul, pow_succ],
      ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp [hr1_n, show r - 1 < n by omega]
  have hbit : ((1 <<< 2048) - 2 : ℕ).testBit r = true := hbit_gen 2047 hr1 (by omega)
  obtain ⟨w, hw, hwbit⟩ := hiter 7 _ ⟨_, by rw [hcov]; exact List.mem_singleton_self _, hbit⟩
  obtain ⟨rep, hrep, rfl⟩ := List.mem_map.mp hw
  rcases testBit_golayStepMask 23 0 rep hwbit with h0 | ⟨s, hs, hreq⟩
  · simp at h0
  · exact ⟨rep, hrep, s, hs, hreq⟩
private lemma golayMaskToWord_allOnes (i : Fin 23) : golayMaskToWord golayAllOnesMask i = 1 := by
  rw [golayMaskToWord_apply, golayAllOnesMask_def, show (8388607 : ℕ) = 2 ^ 23 - 1 by decide,
    Nat.testBit_two_pow_sub_one]; simp [i.2]
private noncomputable def golayBitsFrom (p : (ZMod 2)[X]) (k : ℕ) : ℕ → ℕ
  | 0 => 0 | n + 1 => 2 * golayBitsFrom p (k + 1) n + if p.coeff k ≠ 0 then 1 else 0
private lemma golayBitsFrom_lt (p : (ZMod 2)[X]) : ∀ n k : ℕ, golayBitsFrom p k n < 2 ^ n
  | 0, _ => by simp [golayBitsFrom]
  | n + 1, k => by dsimp [golayBitsFrom]; have := golayBitsFrom_lt p n (k + 1)
                   split_ifs <;> rw [pow_succ'] <;> omega
private lemma golayBitsFrom_testBit (p : (ZMod 2)[X]) :
    ∀ (n k i : ℕ), i < n → (golayBitsFrom p k n).testBit i = decide (p.coeff (k + i) ≠ 0)
  | 0, _, _, hi => by omega
  | _ + 1, k, 0, _ => by dsimp only [golayBitsFrom]; rw [Nat.testBit_eq_decide_div_mod_eq,
      Nat.pow_zero, Nat.div_one, Nat.add_zero]; split_ifs with h0 <;> simp [h0]
  | n + 1, k, i + 1, hi => by
    dsimp only [golayBitsFrom]
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ', ← Nat.div_div_eq_div_mul,
      show (2 * golayBitsFrom p (k + 1) n + if p.coeff k ≠ 0 then 1 else 0) / 2 =
        golayBitsFrom p (k + 1) n from by split_ifs <;> omega,
      ← Nat.testBit_eq_decide_div_mod_eq, golayBitsFrom_testBit p n (k + 1) i (by omega),
      show k + 1 + i = k + (i + 1) by omega]
private lemma golay_codeword_orbit_core
    {c : Fin 23 → ZMod 2} (hc : c ∈ TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly) (hc0 : c ≠ 0) :
    c = (fun _ ↦ 1) ∨ ∃ rep ∈ golayQ1Reps, ∃ s : Fin 23,
        c = golayMaskToWord (golayRot23 (golayPolyMask rep) s.1) ∨
          c = golayMaskToWord (golayRot23 (golayPolyMask rep ^^^ golayAllOnesMask) s.1) := by
  obtain ⟨a_poly, ha_eq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hc
  have hg_deg : golayBinGenPoly.natDegree = 11 := by rw [golayBinGenPoly_def]; compute_degree!
  have hg0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one
    ⟨golayBinCheckPoly, golayBinGenPoly_mul_checkPoly.symm⟩
  have ha0 : a_poly ≠ 0 := fun h0 ↦ hc0 (TauCeti.codewordToPoly_injective (by simp [ha_eq, h0]))
  have ha_deg : a_poly.natDegree < 12 := by
    have hlt := TauCeti.natDegree_codewordToPoly_lt c
    rw [ha_eq, natDegree_mul hg0 ha0, hg_deg] at hlt; omega
  let a := golayBitsFrom a_poly 0 12; have ha_lt := golayBitsFrom_lt a_poly 12 0
  have ha_bit : ∀ i < 12, a.testBit i = decide (a_poly.coeff i ≠ 0) :=
    fun i hi ↦ by simpa [a] using golayBitsFrom_testBit a_poly 12 0 i hi
  have ha_poly_eq : golayPolyOf12 a = a_poly := by
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
      (Polynomial.as_sum_range_C_mul_X_pow' a_poly ha_deg).symm
    rw [ha_bit i (Finset.mem_range.mp hi)]
    by_cases hc0_i : a_poly.coeff i = 0
    · simp [hc0_i]
    · have hc1_i : a_poly.coeff i = 1 := by
        generalize a_poly.coeff i = x at hc0_i ⊢; fin_cases x <;> [exact absurd rfl hc0_i; rfl]
      simp [hc1_i]
  have ha_ne0 : a ≠ 0 := fun ha0_eq ↦ by
    have hlc := ha_bit a_poly.natDegree ha_deg; rw [ha0_eq] at hlc
    simp [leadingCoeff_ne_zero.mpr ha0] at hlc
  have hc_mask : c = golayMaskToWord (golayPolyMask a) := TauCeti.codewordToPoly_injective (by
    rw [codewordToPoly_golayMaskToWord_golayPolyMask, ha_poly_eq, ha_eq, mul_comm])
  by_cases ha_q1 : a = golayQ1Mask
  · left; rw [hc_mask, ha_q1, golayPolyMask_golayQ1Mask]; ext i; exact golayMaskToWord_allOnes i
  · right; let r := if a.testBit 11 then a ^^^ golayQ1Mask else a
    have hr_pos : 1 ≤ r := by
      by_contra hlt1; have hr0 : r = 0 := by omega
      dsimp only [r] at hr0; split_ifs at hr0 with h11
      · exact ha_q1 (by rw [← Nat.xor_zero a, ← Nat.xor_self golayQ1Mask, ← Nat.xor_assoc, hr0,
          Nat.zero_xor])
      · exact ha_ne0 hr0
    obtain ⟨rep, hrep, s, hs23, hstep⟩ := exists_golayStepQ1_eq hr_pos (mod_bit11_lt_2048 ha_lt)
    refine ⟨rep, hrep, ⟨s, hs23⟩, ?_⟩
    have hpoly_r := (golayPolyMask_iterate_golayStepQ1
      ((by decide : ∀ x ∈ golayQ1Reps, x < 2048) rep hrep) s).2
    rw [hstep] at hpoly_r
    have hmask_a : golayPolyMask a =
        if a.testBit 11 then golayPolyMask r ^^^ golayAllOnesMask else golayPolyMask r := by
      dsimp only [r]; split_ifs with h11
      · rw [golayPolyMask_xor, golayPolyMask_golayQ1Mask, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · rfl
    rw [hc_mask, hmask_a]; split_ifs <;> rcases hpoly_r with hpoly | hpoly <;> rw [hpoly]
    · right; rw [golayRot23_xor, golayRot23_allOnes]
    · left; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · left; rfl
    · right; rw [golayRot23_xor, golayRot23_allOnes]
private lemma sum_golayMaskToWord_golayRot23 (x s : ℕ) :
    ∑ i : Fin 23, golayMaskToWord (golayRot23 x s) i = ∑ i : Fin 23, golayMaskToWord x i := by
  rw [golayMaskToWord_golayRot23]
  exact Equiv.sum_comp (TauCeti.cyclicShiftPerm 23 ^ ((23 - s % 23) % 23)) (golayMaskToWord x)

/-- Every nonzero binary Golay codeword `c ∈ cyclicCodeOfGenPoly 23 golayBinGenPoly` lies in the
`golayRot23` cyclic orbit of one of the `179` masks in `golay179Masks` (with even-sum words from
`golayEvenMasks89` and odd-sum words from `golayOddMasks90`). -/
theorem golay_nonzero_codeword_orbit
    {c : Fin 23 → ZMod 2} (hc : c ∈ TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly) (hc0 : c ≠ 0) :
    (∃ m ∈ golay179Masks, ∃ s : Fin 23, c = golayMaskToWord (golayRot23 m s.1)) ∧
      (∑ i : Fin 23, c i = 0 →
        ∃ m ∈ golayEvenMasks89, ∃ s : Fin 23, c = golayMaskToWord (golayRot23 m s.1)) ∧
      (∑ i : Fin 23, c i ≠ 0 → c = (fun _ ↦ 1) ∨
        ∃ m ∈ golayEvenMasks89, ∃ s : Fin 23,
          c = golayMaskToWord (golayRot23 (m ^^^ golayAllOnesMask) s.1)) := by
  have hall_word : (fun _ : Fin 23 ↦ (1 : ZMod 2)) =
      golayMaskToWord (golayRot23 golayAllOnesMask 0) := by
    rw [golayRot23_allOnes]; ext i; exact (golayMaskToWord_allOnes i).symm
  have hall_sum : ∑ _ : Fin 23, (1 : ZMod 2) ≠ 0 := by decide
  rcases golay_codeword_orbit_core hc hc0 with rfl | ⟨rep, hrep, s, hc_eq⟩
  · refine ⟨⟨golayAllOnesMask, by rw [golay179Masks_def, golayOddMasks90_def]; simp, 0,
        hall_word⟩, fun h0 ↦ absurd h0 hall_sum, fun _ ↦ Or.inl rfl⟩
  · have hm_mem : golayPolyMask rep ∈ golayEvenMasks89 := List.mem_map.mpr ⟨rep, hrep, rfl⟩
    rcases hc_eq with rfl | rfl
    · refine ⟨⟨golayPolyMask rep, by rw [golay179Masks_def]; simp [hm_mem], s, rfl⟩,
        fun _ ↦ ⟨golayPolyMask rep, hm_mem, s, rfl⟩, fun hne ↦ absurd ?_ hne⟩
      rw [sum_golayMaskToWord_golayRot23]; exact (golayEvenMasks89_mem_code _ hm_mem).2.1
    · have hmem179 : golayPolyMask rep ^^^ golayAllOnesMask ∈ golay179Masks := by
        rw [golay179Masks_def, golayOddMasks90_def, List.mem_append, List.mem_cons]
        exact Or.inr (Or.inr (List.mem_map.mpr ⟨golayPolyMask rep, hm_mem, rfl⟩))
      refine ⟨⟨_, hmem179, s, rfl⟩, fun h0 ↦ absurd ?_ (golayOddMasks90_mem_code _ (by
          rw [golayOddMasks90_def, List.mem_cons]; exact Or.inr (List.mem_map.mpr
            ⟨golayPolyMask rep, hm_mem, rfl⟩))).2.1,
        fun _ ↦ Or.inr ⟨golayPolyMask rep, hm_mem, s, rfl⟩⟩
      rwa [← sum_golayMaskToWord_golayRot23 _ s.1]

/-- `permAct` orbit decomposition of nonzero binary Golay codewords over `golayEvenMasks89` and
`golayOddMasks90`. -/
theorem golay_nonzero_codeword_orbit_permAct
    {c : Fin 23 → ZMod 2} (hc : c ∈ TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly) (hc0 : c ≠ 0) :
    (∑ i : Fin 23, c i = 0 → ∃ m ∈ golayEvenMasks89, ∃ s : Fin 23,
        c = permAct (TauCeti.cyclicShiftPerm 23 ^ s.1) (golayMaskToWord m)) ∧
      (∑ i : Fin 23, c i ≠ 0 → ∃ m ∈ golayOddMasks90, ∃ s : Fin 23,
        c = permAct (TauCeti.cyclicShiftPerm 23 ^ s.1) (golayMaskToWord m)) := by
  obtain ⟨_, hev, hodd⟩ := golay_nonzero_codeword_orbit hc hc0; refine ⟨fun h0 ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨m, hm, s, rfl⟩ := hev h0
    refine ⟨m, hm, ⟨(23 - s.1) % 23, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [golayMaskToWord_golayRot23, Nat.mod_eq_of_lt s.2]
  · rcases hodd hne with rfl | ⟨m, hm, s, rfl⟩
    · refine ⟨golayAllOnesMask, by rw [golayOddMasks90_def]; simp, 0, ?_⟩
      ext i; rw [permAct_apply]; exact (golayMaskToWord_allOnes _).symm
    · refine ⟨m ^^^ golayAllOnesMask, by
          rw [golayOddMasks90_def, List.mem_cons]; exact Or.inr (List.mem_map.mpr ⟨m, hm, rfl⟩),
        ⟨(23 - s.1) % 23, Nat.mod_lt _ (by decide)⟩, ?_⟩
      rw [golayMaskToWord_golayRot23, Nat.mod_eq_of_lt s.2]

/-- Polynomial-orbit decomposition of nonzero binary Golay codewords over `golayQ1Reps`: every
nonzero `c ∈ cyclicCodeOfGenPoly 23 golayBinGenPoly` equals either `fun _ ↦ 1` or
`polyToCodeword 23 ((X ^ s.1 * codewordToPoly (golayMaskToWord m)) % (X ^ 23 - 1))` for `m` equal
to `golayPolyMask rep` or `golayPolyMask rep ^^^ golayAllOnesMask` (`rep ∈ golayQ1Reps`). -/
theorem golay_nonzero_codeword_poly_orbit
    {c : Fin 23 → ZMod 2} (hc : c ∈ TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly) (hc0 : c ≠ 0) :
    c = (fun _ ↦ 1) ∨ ∃ rep ∈ golayQ1Reps, ∃ s : Fin 23,
      c = TauCeti.polyToCodeword 23 ((X ^ s.1 * TauCeti.codewordToPoly
          (golayMaskToWord (golayPolyMask rep))) % (X ^ 23 - 1)) ∨
        c = TauCeti.polyToCodeword 23 ((X ^ s.1 * TauCeti.codewordToPoly
          (golayMaskToWord (golayPolyMask rep ^^^ golayAllOnesMask))) % (X ^ 23 - 1)) := by
  rcases golay_codeword_orbit_core hc hc0 with rfl | ⟨rep, hrep, s, hor⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rep, hrep, s, ?_⟩; rcases hor with rfl | rfl
    exacts [Or.inl (golayMaskToWord_golayRot23_eq_polyToCodeword _ _),
      Or.inr (golayMaskToWord_golayRot23_eq_polyToCodeword _ _)]

end GolayOrbitAPI

/-! ### Exact SBDH Helpers for Binary Golay (`r = 1..11`) -/

section GolaySBDHHelpers

private noncomputable def golayQ1Poly : (ZMod 2)[X] :=
  X ^ 11 + X ^ 10 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + 1
private noncomputable def golayBinCode : TauCeti.LinearCode (ZMod 2) (Fin 23) :=
  TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly
private noncomputable def golayBinEvenCode : TauCeti.LinearCode (ZMod 2) (Fin 23) :=
  TauCeti.cyclicCodeOfGenPoly 23 ((X - 1) * golayBinGenPoly)
private def golayBinG1C (m : ℕ) : ZMod 2 := if m < 12 ∧ golayG1Mask.testBit m then 1 else 0

private lemma reverse_eq_of_lt {R : Type*} [Semiring R] {p q : R[X]} {n : ℕ}
    (hp : p.natDegree = n) (hq : q.natDegree ≤ n) (h : ∀ k ≤ n, p.coeff (n - k) = q.coeff k) :
    p.reverse = q := by
  ext k; by_cases hk : k ≤ n
  · rw [coeff_reverse, revAt_le (hp ▸ hk), hp]; exact h k hk
  · have hlt := Nat.lt_of_not_ge hk
    rw [coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt (hp ▸ hlt)),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt hlt)]

private lemma golayBinCode_params :
    AtMostOneLinearFactor golayBinCheckPoly ∧ HasIrredFactorDegGeTwo golayBinCheckPoly ∧
      kappaDeg golayBinCheckPoly = 11 ∧ Module.finrank (ZMod 2) golayBinCode = 12 ∧
      (golayBinCode : Set (Fin 23 → ZMod 2)).hammingMinDist = 7 ∧
      (extendedCode golayBinCode : Set (Fin 24 → ZMod 2)).hammingMinDist = 8 ∧
      (∀ c ∈ golayBinEvenCode, c ≠ 0 → 8 ≤ hammingNorm c) ∧
      Submodule.euclideanDual golayBinCode = golayBinEvenCode ∧
      Submodule.euclideanDual golayBinEvenCode = golayBinCode ∧
      Module.finrank (ZMod 2) golayBinEvenCode = 11 ∧
      (∀ c ∈ golayBinCode, ∑ i : Fin 23, c i = 0 → c ∈ golayBinEvenCode) ∧
      (let c₁ := TauCeti.polyToCodeword 23 golayBinGenPoly
       c₁ ∈ golayBinCode ∧ c₁ ≠ 0 ∧
         (∀ i : Fin 23, c₁ i ≠ 0 ↔ decide (golayBinG1C i.1 ≠ 0) = true) ∧
         ∑ i : Fin 23, c₁ i ≠ 0) := by
  have hgh := golayBinGenPoly_mul_checkPoly
  have hq_deg : golayQ1Poly.natDegree = 11 := by rw [golayQ1Poly]; compute_degree!
  have hg_deg : golayBinGenPoly.natDegree = 11 := by rw [golayBinGenPoly_def]; compute_degree!
  have hq_irr : Irreducible golayQ1Poly := by
    refine irreducible_of_dvd_X_pow_sub_one_prime (N := 23) (by decide)
      ⟨golayBinGenPoly * (X - 1), by rw [← hgh, golayBinCheckPoly_def, golayQ1Poly]; ring⟩
      (by rw [golayQ1Poly]; simp only [eval_add, eval_pow, eval_X, eval_one]
          exact (show (1 + 1 + 1 + 1 + 1 + 1 + 1 : ZMod 2) = 1 from rfl) ▸ one_ne_zero)
      (by omega) fun d _ hd ↦ by rw [ZMod.card 2, hq_deg] at *; interval_cases d <;> decide
  have hchk_eq : golayBinCheckPoly = (X - C (1 : ZMod 2)) * golayQ1Poly := by
    rw [golayBinCheckPoly_def, golayQ1Poly, C_1]
  obtain ⟨hlin, hirr, hkap0⟩ := hchk_eq.symm ▸
    atMostOneLinearFactor_and_kappaDeg_of_linear_mul_irreducible (1 : ZMod 2) hq_irr (by omega)
  have hh_deg : golayBinCheckPoly.natDegree = 12 := by
    rw [hchk_eq, natDegree_mul (monic_X_sub_C 1).ne_zero hq_irr.ne_zero, natDegree_X_sub_C, hq_deg]
  have hfin : Module.finrank (ZMod 2) golayBinCode = 12 :=
    (finrank_cyclicCode_mul hgh).1.trans hh_deg
  have hg_ev1 : -golayBinGenPoly.eval 1 = (1 : ZMod 2) := by
    rw [golayBinGenPoly_def]; simp only [eval_add, eval_pow, eval_X, eval_one]; rfl
  obtain ⟨hg_mon, hc₁_mem, hc₁_ne, hc₁_supp, hc₁_wt, hc₁_sum_eq⟩ := genPoly_codeword_props
    (n := 23) (by decide) hg_deg golayBinG1C golayBinGenPoly_coeff_eq rfl (by decide)
  have hc₁_sum : ∑ i : Fin 23, TauCeti.polyToCodeword 23 golayBinGenPoly i ≠ 0 := by
    rw [hc₁_sum_eq]; intro h0; rw [h0, neg_zero] at hg_ev1; exact zero_ne_one hg_ev1
  let eb₁Nat : ℕ → ℕ → ZMod 2 := fun s j ↦
    if j = 23 then 1 else if s ≤ j then golayBinG1C (j - s) else 0
  have hdvd4 : ∀ v ∈ extendedCode golayBinCode, 4 ∣ hammingNorm v := fun v hv ↦ by
    obtain ⟨u, hu⟩ := eq_sum_shift_basis_extendWord hgh hh_deg golayBinG1C
      golayBinGenPoly_coeff_eq hg_ev1 hv
    rw [hu]; exact dvd_four_hammingNorm_of_doublyEven (ebNat := eb₁Nat) (by decide) (by decide) u
  have hmem_even : ∀ c ∈ golayBinCode, ∑ i : Fin 23, c i = 0 → c ∈ golayBinEvenCode := by
    have hcop : IsCoprime (X - 1) golayBinGenPoly := C_1 (R := ZMod 2) ▸
      (irreducible_X_sub_C (1 : ZMod 2)).coprime_iff_not_dvd.mpr
        (mt dvd_iff_isRoot.mp fun he0 ↦ by rw [he0, neg_zero] at hg_ev1; exact zero_ne_one hg_ev1)
    exact fun c hc hsum0 ↦ TauCeti.mem_cyclicCodeOfGenPoly.mpr (hcop.mul_dvd
      (by rw [← C_1, dvd_iff_isRoot, IsRoot, TauCeti.eval_codewordToPoly]; simpa using hsum0)
      (TauCeti.mem_cyclicCodeOfGenPoly.mp hc))
  have hext_ge8 : ∀ c ∈ golayBinCode, c ≠ 0 → 8 ≤ hammingNorm (extendWord c) := fun c hc hc0 ↦ by
    have h4dvd := hdvd4 _ (extendWord_mem_extendedCode hc)
    have hc_ge4 : 4 ≤ hammingNorm c := by
      by_contra hlt4; have := le_hammingNorm_of_checkPolySteps (m := 11) (n := 23) (d := 7)
        (by decide) hg_mon hg_deg ⟨golayBinCheckPoly, hgh.symm⟩
        (fun i ↦ golayBinGenPoly_coeff_eq i.1) (by decide) hc hc0 (by omega); omega
    have hwt := hammingNorm_extendWord c; by_contra hlt8
    have hsum0 : ∑ i : Fin 23, c i = 0 := by by_contra hne; simp [hne] at hwt; omega
    simp only [hsum0, ↓reduceIte, add_zero] at hwt
    let gEvC : Fin 12 → ZMod 2 :=
      fun i ↦ if i.1 ∈ ([0, 2, 5, 8, 9, 10, 11] : List ℕ) then 1 else 0
    have hgEvC : ∀ i : Fin 12, ((X - 1) * golayBinGenPoly).coeff i.1 = gEvC i := fun i ↦ by
      fin_cases i <;>
        simp [gEvC, golayBinGenPoly_def, sub_mul, coeff_X_mul, coeff_X_pow, coeff_X, coeff_one]
    have := le_hammingNorm_of_checkPolySteps (m := 12) (n := 23) (d := 8) (by decide)
      (by rw [← C_1]; exact (monic_X_sub_C 1).mul hg_mon)
      (by rw [← C_1, natDegree_mul (monic_X_sub_C 1).ne_zero hg_mon.ne_zero, natDegree_X_sub_C,
        hg_deg]) ⟨golayQ1Poly, by rw [← hgh, golayBinCheckPoly_def, golayQ1Poly]; ring⟩
      hgEvC (by decide) (hmem_even c hc hsum0) hc0 (by omega); omega
  obtain ⟨hd_G, hd_eG⟩ := hammingMinDist_and_extended_eq_of_ge hc₁_mem hc₁_ne
    (hc₁_wt.trans (by decide)) hc₁_sum hext_ge8
  have hq1_rev : golayQ1Poly.reverse = golayBinGenPoly :=
    reverse_eq_of_lt hq_deg hg_deg.le fun k hk ↦ by
      interval_cases k <;> simp [golayQ1Poly, golayBinGenPoly_def, coeff_X_pow, coeff_X, coeff_one]
  have hX1_rev : (X - 1 : (ZMod 2)[X]).reverse = X - 1 := reverse_eq_of_lt
    (by rw [← C_1, natDegree_X_sub_C]) (by rw [← C_1, natDegree_X_sub_C]) fun k hk ↦ by
      interval_cases k <;> simp [coeff_X, coeff_one]
  have hdual_G : Submodule.euclideanDual golayBinCode = golayBinEvenCode := by
    have h1 := TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq ((mul_comm _ _).trans hgh)
    rwa [show golayBinCheckPoly.reverse = (X - 1) * golayBinGenPoly by
      rw [golayBinCheckPoly_def, ← golayQ1Poly, reverse_mul_of_domain, hX1_rev, hq1_rev]] at h1
  have hdual_ev : Submodule.euclideanDual golayBinEvenCode = golayBinCode := by
    have h1 := TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq (show golayQ1Poly *
        ((X - 1) * golayBinGenPoly) = X ^ 23 - 1 by
      rw [← hgh, golayBinCheckPoly_def, ← golayQ1Poly]; ring)
    rwa [hq1_rev] at h1
  have hfin_ev : Module.finrank (ZMod 2) golayBinEvenCode = 11 := by
    have hs := Submodule.finrank_add_finrank_euclideanDual golayBinCode
    rw [hdual_G, hfin, Fintype.card_fin] at hs; omega
  have heven_ge8 : ∀ c ∈ golayBinEvenCode, c ≠ 0 → 8 ≤ hammingNorm c := fun c hc hc0 ↦ by
    have hsum0 : ∑ i : Fin 23, c i = 0 := by
      have hdvd := dvd_trans (dvd_mul_right (X - 1) _) (TauCeti.mem_cyclicCodeOfGenPoly.mp hc)
      rw [← C_1, dvd_iff_isRoot, IsRoot, TauCeti.eval_codewordToPoly] at hdvd
      simpa using hdvd
    have h8 := hext_ge8 c (TauCeti.cyclicCodeOfGenPoly_antitone (dvd_mul_left _ _) hc) hc0
    rwa [hammingNorm_extendWord, ite_eq_left_iff.mpr fun h ↦ absurd hsum0 h, add_zero] at h8
  exact ⟨hlin, hirr, hkap0.trans hq_deg, hfin, hd_G, hd_eG, heven_ge8, hdual_G, hdual_ev,
    hfin_ev, hmem_even, hc₁_mem, hc₁_ne, hc₁_supp, hc₁_sum⟩
private lemma golayPop23_le_or_left (x y : ℕ) : golayPop23 x ≤ golayPop23 (x ||| y) := by
  rw [golayPop23_eq_hammingNorm, golayPop23_eq_hammingNorm, hammingNorm, hammingNorm]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, golayMaskToWord_apply,
    Nat.testBit_or] at hi ⊢; rcases hbx : x.testBit i.1 with _ | _ <;> simp_all
private def allRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | _, 0, _ => true | lo, n + 1, f => f lo && allRange (lo + 1) n f
private lemma allRange_spec {f : ℕ → Bool} :
    ∀ n lo x : ℕ, allRange lo n f = true → lo ≤ x → x < lo + n → f x = true
  | 0, _, _, _, hlo, hhi => by omega
  | _ + 1, lo, x, h, hlo, hhi => by
    simp only [allRange, Bool.and_eq_true] at h; rcases eq_or_lt_of_le hlo with rfl | hlt
    exacts [h.1, allRange_spec _ (lo + 1) x h.2 hlt (by omega)]
private def golayChkK : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, bound, _, acc => decide (bound ≤ golayPop23 acc)
  | k + 1, lo, bound, rots, acc => decide (bound ≤ golayPop23 acc) ||
      allRange lo (11 - lo) fun t ↦ golayChkK k (t + 1) bound rots (acc ||| rots.getD t 0)
private lemma golayChkK_spec : ∀ (k lo bound : ℕ) (rots : List ℕ) (acc : ℕ) (ts : List ℕ),
    ts.length = k → ts.Pairwise (· < ·) → (∀ t ∈ ts, lo ≤ t ∧ t < 11) →
    golayChkK k lo bound rots acc = true →
    bound ≤ golayPop23 (ts.foldl (fun w t ↦ w ||| rots.getD t 0) acc)
  | 0, _, _, _, _, [], _, _, _, hchk => of_decide_eq_true hchk
  | k + 1, lo, bound, rots, acc, t₀ :: ts', hlen, hpw, hbd, hchk => by
    have hfold_le : ∀ (l : List ℕ) (a : ℕ),
        golayPop23 a ≤ golayPop23 (l.foldl (fun w t ↦ w ||| rots.getD t 0) a) := fun l ↦ by
      induction l with
      | nil => exact fun _ ↦ le_rfl
      | cons _ _ ih => exact fun a ↦ (golayPop23_le_or_left a _).trans (ih _)
    simp only [golayChkK, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hb | hall
    · exact hb.trans (hfold_le (t₀ :: ts') acc)
    · obtain ⟨ht₀_lo, _⟩ := hbd t₀ List.mem_cons_self
      obtain ⟨hrel, hpw'⟩ := List.pairwise_cons.mp hpw
      exact golayChkK_spec k (t₀ + 1) bound rots _ ts' (by simpa using hlen) hpw'
        (fun t ht ↦ ⟨Nat.succ_le_of_lt (hrel t ht), (hbd t (List.mem_cons_of_mem _ ht)).2⟩)
        (allRange_spec (11 - lo) lo t₀ hall ht₀_lo (by omega))
private lemma list_all_of_chunks3 {P : ℕ → Bool} {l : List ℕ} (h1 : (l.take 30).all P = true)
    (h2 : ((l.drop 30).take 30).all P = true) (h3 : ((l.drop 30).drop 30).all P = true) :
    l.all P = true := by
  rw [← List.take_append_drop 30 l, List.all_append, Bool.and_eq_true]
  exact ⟨h1, by rw [← List.take_append_drop 30 (l.drop 30), List.all_append, Bool.and_eq_true];
                 exact ⟨h2, h3⟩⟩
private def golayRots23 (m : ℕ) : List ℕ :=
  (List.range 11).map fun t ↦ golayRot23 m ((23 - t % 23) % 23)
private lemma golayChk_even_4 : (golayEvenMasks89.all fun m ↦ golayChkK 3 1 16 (golayRots23 m) m) =
    true := list_all_of_chunks3 (by decide) (by decide) (by decide)
private lemma golayChk_odd_4 : (golayOddMasks90.all fun m ↦ golayChkK 3 1 15 (golayRots23 m) m) =
    true := list_all_of_chunks3 (by decide) (by decide) (by decide)
private lemma golayChk_even_5 : (golayEvenMasks89.all fun m ↦ golayChkK 4 1 17 (golayRots23 m) m) =
    true := list_all_of_chunks3 (by decide) (by decide) (by decide)
private lemma golayChk_odd_5 : (golayOddMasks90.all fun m ↦ golayChkK 4 1 16 (golayRots23 m) m) =
    true := list_all_of_chunks3 (by decide) (by decide) (by decide)
private lemma orderEmb_mem_iff {n : ℕ} (T : Finset (Fin n)) (P : Fin n → Prop) :
    (∃ s : Fin T.card, P (T.orderEmbOfFin rfl s)) ↔ ∃ t ∈ T, P t :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨_, T.orderEmbOfFin_mem rfl s, hs⟩, fun ⟨t, ht, hp⟩ ↦
    ⟨(T.orderIsoOfFin rfl).symm ⟨t, ht⟩, by rwa [show T.orderEmbOfFin rfl
      ((T.orderIsoOfFin rfl).symm ⟨t, ht⟩) = t from
        congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)]⟩⟩

private lemma golay_supportUnion_r4_r5 {T : Finset (Fin 11)} (hr : T.card = 4 ∨ T.card = 5)
    {c : Fin 23 → ZMod 2} (hc : c ∈ golayBinCode) (hc0 : c ≠ 0) :
    let U := Finset.univ.filter fun i : Fin 23 ↦
      ∃ t ∈ T, permAct (TauCeti.cyclicShiftPerm 23 ^ t.1) c i ≠ 0
    11 + T.card ≤ U.card ∧ (∑ i : Fin 23, c i = 0 → 12 + T.card ≤ U.card) := by
  intro U; have hT_pos : 0 < T.card := by omega
  let t₀ := T.min' (Finset.card_pos.mp hT_pos)
  let shift : Fin 11 → Fin 11 := fun t ↦ ⟨t.1 - t₀.1, by omega⟩; let T' := T.image shift
  have hT'_card : T'.card = T.card := Finset.card_image_of_injOn fun t₁ h1 t₂ h2 heq ↦ Fin.ext
    (by have := T.min'_le t₁ h1; have := T.min'_le t₂ h2
        have := congrArg Fin.val heq; dsimp only [shift] at this; omega)
  have h0_mem : (0 : Fin 11) ∈ T' :=
    Finset.mem_image.mpr ⟨t₀, T.min'_mem _, Fin.ext (Nat.sub_self _)⟩
  let c' := permAct (TauCeti.cyclicShiftPerm 23 ^ t₀.1) c
  have hc'_mem : c' ∈ golayBinCode := by
    dsimp only [c']; rw [permAct_cyclicShiftPerm_pow_eq_iterate]
    exact cyclicShiftAct_iterate_mem (TauCeti.isCyclicCode_cyclicCodeOfGenPoly
      ⟨golayBinCheckPoly, golayBinGenPoly_mul_checkPoly.symm⟩) t₀.1 hc
  have hc'0 : c' ≠ 0 := fun h0 ↦ hc0 (funext fun i ↦ by
    have h1 := congrFun h0 ((TauCeti.cyclicShiftPerm 23 ^ t₀.1).symm i)
    dsimp only [c'] at h1; rwa [permAct_apply, Equiv.apply_symm_apply] at h1)
  have hsum_eq : ∑ i : Fin 23, c' i = ∑ i : Fin 23, c i := Equiv.sum_comp _ c
  have hperm : ∀ t ∈ T, ∀ i : Fin 23, permAct (TauCeti.cyclicShiftPerm 23 ^ (shift t).1) c' i =
      permAct (TauCeti.cyclicShiftPerm 23 ^ t.1) c i := fun t ht i ↦ by
    have hle : t₀.1 ≤ t.1 := T.min'_le t ht; dsimp only [c', shift]
    simp only [permAct_apply, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
  have hcomm : ∀ (a b : ℕ) (w : Fin 23 → ZMod 2) (i : Fin 23),
      permAct (TauCeti.cyclicShiftPerm 23 ^ a) (permAct (TauCeti.cyclicShiftPerm 23 ^ b) w) i =
        permAct (TauCeti.cyclicShiftPerm 23 ^ a) w ((TauCeti.cyclicShiftPerm 23 ^ b) i) :=
    fun a b w i ↦ by simp only [permAct_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm b a]
  have hbound : ∀ (b m : ℕ) (s : Fin 23),
      c' = permAct (TauCeti.cyclicShiftPerm 23 ^ s.1) (golayMaskToWord m) →
      golayChkK (T.card - 1) 1 b (golayRots23 m) m = true → b ≤ U.card := fun b m s hc'_eq hchk ↦ by
    have hU_eq : U.card = (Finset.univ.filter fun i : Fin 23 ↦
        ∃ t' ∈ T', permAct (TauCeti.cyclicShiftPerm 23 ^ t'.1) (golayMaskToWord m) i ≠ 0).card :=
      Finset.card_bij (fun i _ ↦ (TauCeti.cyclicShiftPerm 23 ^ s.1) i)
        (fun i hi ↦ by
          obtain ⟨t, ht, hne⟩ := (Finset.mem_filter.mp hi).2
          rw [← hperm t ht i, hc'_eq, hcomm] at hne
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, shift t,
            Finset.mem_image.mpr ⟨t, ht, rfl⟩, hne⟩)
        (fun _ _ _ _ h ↦ (TauCeti.cyclicShiftPerm 23 ^ s.1).injective h)
        (fun j hj ↦ by
          obtain ⟨t', ht', hne⟩ := (Finset.mem_filter.mp hj).2
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
          refine ⟨(TauCeti.cyclicShiftPerm 23 ^ s.1).symm j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, t, ht, ?_⟩, Equiv.apply_symm_apply _ j⟩
          rw [← hperm t ht _, hc'_eq, hcomm, Equiv.apply_symm_apply]; exact hne)
    rw [hU_eq]; let e := T'.orderEmbOfFin hT'_card
    have he0 : (e ⟨0, hT_pos⟩).1 = 0 := by
      have hi0 := congrArg (Fin.val ∘ Subtype.val)
        ((T'.orderIsoOfFin hT'_card).apply_symm_apply ⟨0, h0_mem⟩)
      have hle := e.monotone (show (⟨0, hT_pos⟩ : Fin T.card) ≤
        (T'.orderIsoOfFin hT'_card).symm ⟨0, h0_mem⟩ from Nat.zero_le _)
      change (e ((T'.orderIsoOfFin hT'_card).symm ⟨0, h0_mem⟩)).1 = 0 at hi0; omega
    let rots := golayRots23 m
    have hfold_le : ∀ (ts : List ℕ) (acc : ℕ), (∀ t ∈ ts, ∃ t' ∈ T', t'.1 = t) →
        (∀ i : Fin 23, acc.testBit i.1 = true →
          ∃ t' ∈ T', permAct (TauCeti.cyclicShiftPerm 23 ^ t'.1) (golayMaskToWord m) i ≠ 0) →
        golayPop23 (ts.foldl (fun w t ↦ w ||| rots.getD t 0) acc) ≤
          (Finset.univ.filter fun i : Fin 23 ↦ ∃ t' ∈ T',
            permAct (TauCeti.cyclicShiftPerm 23 ^ t'.1) (golayMaskToWord m) i ≠ 0).card :=
      fun ts ↦ by induction ts with
      | nil => intro acc _ hacc; rw [List.foldl_nil, golayPop23_eq_hammingNorm, hammingNorm]
               exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                 hacc i (by simpa [golayMaskToWord_apply] using (Finset.mem_filter.mp hi).2)⟩
      | cons t ts' ih =>
        intro acc hts hacc; rw [List.foldl_cons]
        refine ih _ (fun x hx ↦ hts x (List.mem_cons_of_mem _ hx)) fun i hi ↦ ?_
        rw [Nat.testBit_or, Bool.or_eq_true] at hi; rcases hi with ha | hr_bit
        · exact hacc i ha
        · obtain ⟨t', ht', rfl⟩ := hts t List.mem_cons_self
          have hget : rots.getD t'.1 0 = golayRot23 m ((23 - t'.1 % 23) % 23) := by
            dsimp only [rots, golayRots23]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range t'.2]; rfl
          refine ⟨t', ht', ?_⟩; rw [permAct_cyclicShiftPerm_golayMaskToWord m t'.1, ← hget]
          simpa [golayMaskToWord_apply] using hr_bit
    let ts : List ℕ := List.ofFn fun i : Fin (T.card - 1) ↦ (e ⟨i.1 + 1, by omega⟩).1
    exact (golayChkK_spec (T.card - 1) 1 b rots m ts List.length_ofFn
      (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        simp only [ts, List.getElem_ofFn]; exact e.strictMono (by simpa [Fin.lt_def] using hij))
      (fun t ht ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
                     have := e.strictMono (show (⟨0, hT_pos⟩ : Fin T.card) <
                       ⟨i.1 + 1, by omega⟩ from Nat.zero_lt_succ i.1)
                     exact ⟨by omega, (e _).2⟩) hchk).trans (hfold_le ts m
      (fun t ht ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
                     exact ⟨_, T'.orderEmbOfFin_mem hT'_card _, rfl⟩)
      (fun i hi ↦ ⟨0, h0_mem, by simpa [permAct_apply, golayMaskToWord_apply] using hi⟩))
  obtain ⟨hev, hodd⟩ := golay_nonzero_codeword_orbit_permAct hc'_mem hc'0
  have h12 : ∑ i : Fin 23, c i = 0 → 12 + T.card ≤ U.card := fun h0 ↦ by
    obtain ⟨m, hm, s, hs⟩ := hev (hsum_eq.trans h0); rcases hr with hr4 | hr5
    · rw [hr4]; exact hbound 16 m s hs
        ((by omega : T.card - 1 = 3) ▸ List.all_eq_true.mp golayChk_even_4 m hm)
    · rw [hr5]; exact hbound 17 m s hs
        ((by omega : T.card - 1 = 4) ▸ List.all_eq_true.mp golayChk_even_5 m hm)
  refine ⟨?_, h12⟩
  by_cases h0 : ∑ i : Fin 23, c i = 0
  · exact Nat.le_trans (by omega) (h12 h0)
  · obtain ⟨m, hm, s, hs⟩ := hodd (fun hz ↦ h0 (hsum_eq.symm.trans hz)); rcases hr with hr4 | hr5
    · rw [hr4]; exact hbound 15 m s hs
        ((by omega : T.card - 1 = 3) ▸ List.all_eq_true.mp golayChk_odd_4 m hm)
    · rw [hr5]; exact hbound 16 m s hs
        ((by omega : T.card - 1 = 4) ▸ List.all_eq_true.mp golayChk_odd_5 m hm)

private lemma le_card_supportUnion_of_dual_minDist {C : TauCeti.LinearCode (ZMod 2) (Fin 23)}
    {dPerp r : ℕ} (hdual : ∀ y ∈ Submodule.euclideanDual C, y ≠ 0 → dPerp ≤ hammingNorm y)
    {w : Fin r → Fin 23 → ZMod 2} (hw_mem : ∀ s, w s ∈ C) (hw_li : LinearIndependent (ZMod 2) w)
    (hU : 23 < (Finset.univ.filter fun i : Fin 23 ↦ ∃ s, w s i ≠ 0).card + dPerp) :
    r + Module.finrank (ZMod 2) (Submodule.euclideanDual C) ≤
      (Finset.univ.filter fun i : Fin 23 ↦ ∃ s, w s i ≠ 0).card := by
  let U := Finset.univ.filter fun i : Fin 23 ↦ ∃ s, w s i ≠ 0
  let S : Set (Fin 23) := (U : Set (Fin 23)); change 23 < U.card + dPerp at hU
  have hU23 : U.card ≤ 23 := (Finset.card_le_univ U).trans_eq (Fintype.card_fin 23)
  have hbot : TauCeti.shorten (Submodule.euclideanDual C) Sᶜ = ⊥ := by
    rw [eq_bot_iff]; intro z hz; obtain ⟨y, hyC, hy0, hyz⟩ := TauCeti.mem_shorten.mp hz
    have hy_zero : y = 0 := by
      by_contra hne; have hd := hdual y hyC hne
      have hcard := Finset.card_le_card (fun i hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hiU ↦ (Finset.mem_filter.mp hi).2 (hy0 i (by simpa [S] using hiU))⟩ :
          Finset.univ.filter (fun i : Fin 23 ↦ y i ≠ 0) ⊆ Finset.univ \ U)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
        Fintype.card_fin] at hcard; change hammingNorm y ≤ 23 - U.card at hcard; omega
    rw [Submodule.mem_bot]; ext j; rw [← hyz j, hy_zero]; rfl
  have hfr_punct : Module.finrank (ZMod 2) (TauCeti.puncture (Submodule.euclideanDual C) S) =
      Module.finrank (ZMod 2) (Submodule.euclideanDual C) := by
    have hsum := TauCeti.finrank_puncture_add_finrank_shorten_compl (Submodule.euclideanDual C) S
    rwa [hbot, finrank_bot, add_zero] at hsum
  have hfr_short : Module.finrank (ZMod 2) (TauCeti.shorten C S) +
      Module.finrank (ZMod 2) (Submodule.euclideanDual C) = U.card := by
    have hs := Submodule.finrank_add_finrank_euclideanDual (TauCeti.shorten C S)
    rwa [TauCeti.euclideanDual_shorten, hfr_punct, show Fintype.card S = U.card by simp [S]] at hs
  let v : Fin r → TauCeti.shorten C S := fun s ↦ ⟨fun j : S ↦ w s j.1, TauCeti.mem_shorten.mpr
    ⟨w s, hw_mem s, fun i hi ↦ by by_contra hne; exact hi (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, s, hne⟩), fun _ ↦ rfl⟩⟩
  have hv_li : LinearIndependent (ZMod 2) v := Fintype.linearIndependent_iff.mpr fun g hg ↦
    Fintype.linearIndependent_iff.mp hw_li g (funext fun i ↦ by
      by_cases hi : i ∈ S
      · simpa [v] using congrFun (congrArg Subtype.val hg) ⟨i, hi⟩
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact Finset.sum_eq_zero fun s _ ↦ by
          have h0 : w s i = 0 := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hne⟩)
          rw [h0, mul_zero])
  have hle := hv_li.fintype_card_le_finrank; rw [Fintype.card_fin] at hle
  change r + Module.finrank (ZMod 2) (Submodule.euclideanDual C) ≤ U.card; omega

private lemma golay_supportUnion_ge_of_card_ge4 {T : Finset (Fin 11)} (hT : 4 ≤ T.card)
    {c : Fin 23 → ZMod 2} (hc : c ∈ golayBinCode) (hc0 : c ≠ 0) :
    let U := Finset.univ.filter fun i : Fin 23 ↦
      ∃ t ∈ T, permAct (TauCeti.cyclicShiftPerm 23 ^ t.1) c i ≠ 0
    11 + T.card ≤ U.card ∧ (∑ i : Fin 23, c i = 0 → 12 + T.card ≤ U.card) := by
  intro U; rcases lt_or_ge T.card 6 with hT6 | hT6
  · exact golay_supportUnion_r4_r5 (by omega) hc hc0
  · obtain ⟨hlin, hirr, hkap, hfin, hd_G, _, heven_ge8, hdual_G, hdual_ev, hfin_ev,
      hmem_even, _⟩ := golayBinCode_params
    have hT_le : T.card ≤ 11 := (Finset.card_le_univ T).trans_eq (Fintype.card_fin 11)
    obtain ⟨T₅, hT₅_sub, hT₅_card⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ T.card)
    have hU₅_card : (Finset.univ.filter fun i : Fin 23 ↦
        ∃ t ∈ T₅, permAct (TauCeti.cyclicShiftPerm 23 ^ t.1) c i ≠ 0).card ≤ U.card :=
      Finset.card_le_card fun i hi ↦ let ⟨t, ht, hne⟩ := (Finset.mem_filter.mp hi).2
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, hT₅_sub ht, hne⟩
    obtain ⟨hU₅_11, hU₅_12⟩ := golay_supportUnion_r4_r5 (Or.inr hT₅_card) hc hc0
    have hU_ge16 : 16 ≤ U.card := by
      rw [hT₅_card] at hU₅_11; exact Nat.le_trans (by omega) hU₅_card
    have hU_ge17 : ∑ i : Fin 23, c i = 0 → 17 ≤ U.card := fun hs ↦ by
      have h17 := hU₅_12 hs; rw [hT₅_card] at h17; exact Nat.le_trans (by omega) hU₅_card
    have hc_lt23 : c ≠ (fun _ ↦ 1) → hammingNorm c < 23 := fun hc1 ↦ by
      by_contra hge
      have heq := le_antisymm ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin 23))
        (Nat.le_of_not_lt hge)
      exact hc1 (funext fun i ↦ by
        have hne := (Finset.card_filter_eq_iff.mp heq) i (Finset.mem_univ i)
        generalize hx : c i = x; fin_cases x <;> [exact absurd hx hne; rfl])
    let w : Fin T.card → Fin 23 → ZMod 2 :=
      fun s ↦ permAct (TauCeti.cyclicShiftPerm 23 ^ (T.orderEmbOfFin rfl s).1) c
    have hU_w : (Finset.univ.filter fun i : Fin 23 ↦ ∃ s, w s i ≠ 0) = U := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, U]
      exact orderEmb_mem_iff T fun t ↦ permAct (TauCeti.cyclicShiftPerm 23 ^ t.1) c i ≠ 0
    have hw_li : hammingNorm c < 23 → LinearIndependent (ZMod 2) w := fun hlt ↦ by
      have h11 := (linearIndependent_cyclicShifts_of_mem_cyclicCode golayBinGenPoly_mul_checkPoly
        hlin hirr hc hc0 hlt hkap.symm.le).comp (T.orderEmbOfFin rfl)
          (T.orderEmbOfFin rfl).injective
      simpa only [w, permAct_cyclicShiftPerm_pow_eq_iterate, Function.comp_def] using h11
    refine ⟨?_, fun hs ↦ ?_⟩
    · by_cases hc1 : c = fun _ ↦ 1
      · obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        have hfull : U = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₀, ht₀, by simp [permAct_apply, hc1]⟩
        rw [hfull, Finset.card_univ, Fintype.card_fin]; omega
      · have hdual_bnd := le_card_supportUnion_of_dual_minDist (C := golayBinCode) (w := w)
          (fun y hy hy0 ↦ heven_ge8 y (hdual_G ▸ hy) hy0) (fun s ↦ by
            dsimp only [w]; rw [permAct_cyclicShiftPerm_pow_eq_iterate]
            exact cyclicShiftAct_iterate_mem (TauCeti.isCyclicCode_cyclicCodeOfGenPoly
              ⟨golayBinCheckPoly, golayBinGenPoly_mul_checkPoly.symm⟩) _ hc)
          (hw_li (hc_lt23 hc1)) (by rw [hU_w]; omega)
        rw [hU_w, hdual_G, hfin_ev] at hdual_bnd; omega
    · have hc_ne1 : c ≠ fun _ ↦ 1 := fun h1 ↦ by
        rw [h1] at hs; exact (by decide : ∑ _ : Fin 23, (1 : ZMod 2) ≠ 0) hs
      have hdual_bnd := le_card_supportUnion_of_dual_minDist (C := golayBinEvenCode) (w := w)
        (fun y hy hy0 ↦ hd_G.symm.le.trans (Set.hammingMinDist_le_hammingNorm
          golayBinCode.zero_mem (hdual_ev ▸ hy) hy0))
        (fun s ↦ by
          dsimp only [w]; rw [permAct_cyclicShiftPerm_pow_eq_iterate]
          have hdvd : (X - 1) * golayBinGenPoly ∣ X ^ 23 - 1 := ⟨golayQ1Poly, by
            rw [← golayBinGenPoly_mul_checkPoly, golayBinCheckPoly_def, ← golayQ1Poly]; ring⟩
          exact cyclicShiftAct_iterate_mem (TauCeti.isCyclicCode_cyclicCodeOfGenPoly hdvd) _
            (hmem_even c hc hs))
        (hw_li (hc_lt23 hc_ne1)) (by rw [hU_w]; have := hU_ge17 hs; omega)
      rw [hU_w, hdual_ev, hfin] at hdual_bnd; omega

private lemma golay_R1_ER1_exact_sbdh :
    let R₁ := regularTypeIGRC golayBinCode (TauCeti.cyclicShiftPerm 23) 11
    let ER₁ := regularTypeIGRC (extendedCode golayBinCode) (extendedCyclicPerm 23) 11
    (∀ r : ℕ, 1 ≤ r → r ≤ 11 → subBlockMinDist R₁ r =
      ([0, 7, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22] : List ℕ).getD r 0) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 11 → subBlockMinDist ER₁ r =
      ([0, 8, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23] : List ℕ).getD r 0) := by
  intro R₁ ER₁
  obtain ⟨hlin, hirr, hkap, hfin, hd_G, hd_eG, _, _, _, _, _,
    hc₁_mem, hc₁_ne, hc₁_supp, hc₁_sum⟩ := golayBinCode_params
  have hG_ne : golayBinCode ≠ ⊥ := fun hb ↦ by have := Submodule.finrank_eq_zero.mpr hb; omega
  have heG_ne : extendedCode golayBinCode ≠ ⊥ := fun hb ↦ by
    have := Submodule.finrank_eq_zero.mpr hb; rw [finrank_extendedCode] at this; omega
  have hge_R1_4 : ∀ r, 4 ≤ r → r ≤ 11 → 11 + r ≤ subBlockMinDist R₁ r := fun r hr4 hr11 ↦ by
    rw [le_subBlockMinDist_iff hr11]; intro T hT
    rw [le_blockMinDist_iff_blockWeight (subBlockCodeFinset_ne_bot hG_ne _ (by omega))]
    intro y hy hy0; obtain ⟨w, hw, hwy⟩ := mem_subBlockCodeFinset.mp hy
    obtain ⟨c, hc, hwc⟩ := mem_regularTypeIGRC.mp hw
    have hc0 : c ≠ 0 := fun hcz ↦ hy0 (funext fun idx ↦ by
      rcases hpi : finProdFinEquiv.symm idx with ⟨s, i⟩
      rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
        ← hwy s i, congrFun (hwc _) i, hcz]; rfl)
    rw [blockWeight_def, show (Finset.univ.filter fun i : Fin 23 ↦ ∃ s : Fin T.card,
        y (finProdFinEquiv (s, i)) ≠ 0) = Finset.univ.filter fun i : Fin 23 ↦
        ∃ t ∈ T, permAct (TauCeti.cyclicShiftPerm 23 ^ t.1) c i ≠ 0 from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (exists_congr fun s ↦ by rw [← hwy s i, congrFun (hwc _) i]).trans
        (orderEmb_mem_iff T fun t ↦ permAct (TauCeti.cyclicShiftPerm 23 ^ t.1) c i ≠ 0)]
    exact hT ▸ (golay_supportUnion_ge_of_card_ge4 (by omega) hc hc0).1
  have hge_ER1_4 : ∀ r, 4 ≤ r → r ≤ 11 → 12 + r ≤ subBlockMinDist ER₁ r := fun r hr4 hr11 ↦ by
    rw [le_subBlockMinDist_iff hr11]; intro T hT
    rw [le_blockMinDist_iff_blockWeight (subBlockCodeFinset_ne_bot heG_ne _ (by omega))]
    intro y hy hy0; obtain ⟨w, hw, hwy⟩ := mem_subBlockCodeFinset.mp hy
    obtain ⟨v, hv, hwv⟩ := mem_regularTypeIGRC.mp hw
    let c : Fin 23 → ZMod 2 := fun i ↦ v i.castSucc
    have hc : c ∈ golayBinCode := (mem_extendedCode.mp hv).1
    have hv_eq : v = extendWord c := funext (Fin.lastCases
      ((mem_extendedCode.mp hv).2.trans (extendWord_last c).symm) (fun _ ↦ by simp [c]))
    have h0e : extendWord (0 : Fin 23 → ZMod 2) = 0 := funext (Fin.lastCases
      (by rw [extendWord_last]; simp) (fun _ ↦ by rw [extendWord_castSucc]; rfl))
    have hc0 : c ≠ 0 := fun hcz ↦ hy0 (funext fun idx ↦ by
      rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
      rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
        ← hwy s j, congrFun (hwv _) j, hv_eq, hcz, h0e]; rfl)
    let U := Finset.univ.filter fun i : Fin 23 ↦
      ∃ t ∈ T, permAct (TauCeti.cyclicShiftPerm 23 ^ t.1) c i ≠ 0
    have hrest : (∑ i : Fin 23, if ∃ s : Fin T.card,
        y (finProdFinEquiv (s, i.castSucc)) ≠ 0 then 1 else 0) = U.card := by
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun i _ ↦ if_congr
        ((exists_congr fun s ↦ by rw [← hwy s i.castSucc, congrFun (hwv _) _, hv_eq,
          permAct_extendedCyclicPerm_pow_extendWord, extendWord_castSucc]).trans
          (orderEmb_mem_iff T fun t ↦ permAct (TauCeti.cyclicShiftPerm 23 ^ t.1) c i ≠ 0))
        rfl rfl
    have hpt : ∀ s : Fin T.card, y (finProdFinEquiv (s, Fin.last 23)) = -∑ i : Fin 23, c i :=
      fun s ↦ by
        rw [← hwy s _, congrFun (hwv _) _, hv_eq, permAct_extendedCyclicPerm_pow_extendWord,
          extendWord_last, neg_inj, permAct_def]; exact Equiv.sum_comp _ c
    obtain ⟨h11, h12⟩ := golay_supportUnion_ge_of_card_ge4 (by omega : 4 ≤ T.card) hc hc0
    change 11 + T.card ≤ U.card at h11; change _ → 12 + T.card ≤ U.card at h12
    rw [blockWeight_def, Finset.card_filter, Fin.sum_univ_castSucc, hrest]
    by_cases hs : ∑ i : Fin 23, c i = 0
    · have h0 : ¬ ∃ s : Fin T.card, y (finProdFinEquiv (s, Fin.last 23)) ≠ 0 :=
        fun ⟨s, hne⟩ ↦ hne (by rw [hpt s, hs, neg_zero])
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0), add_zero]; have := h12 hs; omega
    · have h1 : ∃ s : Fin T.card, y (finProdFinEquiv (s, Fin.last 23)) ≠ 0 :=
        ⟨⟨0, by omega⟩, by rw [hpt ⟨0, by omega⟩, neg_ne_zero]; exact hs⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]; omega
  let s₁ : ℕ → Bool := fun k ↦ decide (golayBinG1C k ≠ 0)
  have hlast_t₁ : (∑ k : Fin 23, TauCeti.polyToCodeword 23 golayBinGenPoly k ≠ 0) ↔
      true = true := ⟨fun _ ↦ rfl, fun _ ↦ hc₁_sum⟩
  have hr123 : ∀ {r d₀ : ℕ} {f : ℕ → ℕ}, 1 ≤ r → r < 4 → d₀ = 0 ∨ d₀ = 1 →
      (∀ ts : List ℕ, ts.length = r → ts.Nodup → (∀ t ∈ ts, t < 11) →
        f r ≤ (List.range 23).countP (fun j ↦ ts.any fun t ↦ s₁ ((j + t) % 23)) + d₀) →
      (∀ k, 1 ≤ k → k < 4 → TauCeti.griesmerBound 2 k (7 + d₀) ≤ f k) →
      f r = (if d₀ = 0 then [0, 7, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22]
        else [0, 8, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23]).getD r 0 := by
    intro r d₀ f hr1 hr4 hd₀ hub hgb
    have hub_r := hub (List.range r) List.length_range List.nodup_range
      (fun _ ht ↦ (List.mem_range.mp ht).trans (by omega))
    have hgb_r := hgb r hr1 hr4
    rcases hd₀ with rfl | rfl <;> interval_cases r <;> exact le_antisymm (hub_r.trans (by decide))
      (le_of_eq_of_le (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ]) hgb_r)
  refine ⟨fun r hr1 hr11 ↦ ?_, fun r hr1 hr11 ↦ ?_⟩
  · have hsing : subBlockMinDist R₁ r ≤ 11 + r := by
      have hs := subBlockMinDist_le_singleton_of_emb (m := 11) (TauCeti.cyclicShiftPerm 23) id
        Function.injective_id (fun _ ↦ rfl) (C₀ := golayBinCode) (by rw [hfin]; decide) hr1 hr11
      rw [hfin] at hs; omega
    rcases lt_or_ge r 4 with hr4 | hr4
    · refine hr123 hr1 hr4 (Or.inl rfl)
        (fun ts h1 h2 h3 ↦ (subBlockMinDist_cyclic_le_countP (m := 11) hc₁_mem hc₁_ne s₁ hc₁_supp
          ts h3 h2 h1 (by omega)).trans (by simp)) fun k hk1 hk4 ↦ ?_
      have hb := subBlockMinDist_regularTypeIGRC_cyclic_ge golayBinGenPoly_mul_checkPoly hlin hirr
        hkap.symm.le hk1 (by omega : k ≤ 11)
      rw [ZMod.card 2] at hb; change TauCeti.griesmerBound 2 k
        (golayBinCode : Set (Fin 23 → ZMod 2)).hammingMinDist ≤ _ at hb; rwa [hd_G] at hb
    · have hlo := hge_R1_4 r hr4 hr11
      have hl : ([0, 7, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22] : List ℕ).getD r 0 = 11 + r := by
        interval_cases r <;> decide
      omega
  · have hsing : subBlockMinDist ER₁ r ≤ 12 + r := by
      have hs := subBlockMinDist_le_singleton_of_emb (m := 11) (extendedCyclicPerm 23) Fin.castSucc
        (Fin.castSucc_injective 23) (extendedCyclicPerm_castSucc 23)
        (C₀ := extendedCode golayBinCode) (by rw [finrank_extendedCode, hfin]; decide) hr1 hr11
      rw [finrank_extendedCode, hfin] at hs; omega
    rcases lt_or_ge r 4 with hr4 | hr4
    · refine hr123 hr1 hr4 (Or.inr rfl)
        (fun ts h1 h2 h3 ↦ by
          simpa [add_comm] using subBlockMinDist_extendedCyclic_le_countP
            (m := 11) hc₁_mem hc₁_ne s₁ hc₁_supp true hlast_t₁ ts h3 h2 h1 (by omega))
        fun k hk1 hk4 ↦ ?_
      have hb := subBlockMinDist_regularTypeIGRC_extendedCyclic_ge golayBinGenPoly_mul_checkPoly
        hlin hirr (by change (extendedCode golayBinCode : Set (Fin 24 → ZMod 2)).hammingMinDist =
          (golayBinCode : Set (Fin 23 → ZMod 2)).hammingMinDist + 1; rw [hd_eG, hd_G])
        hkap.symm.le hk1 (by omega : k ≤ 11)
      rw [ZMod.card 2] at hb; change TauCeti.griesmerBound 2 k
        ((golayBinCode : Set (Fin 23 → ZMod 2)).hammingMinDist + 1) ≤ _ at hb; rwa [hd_G] at hb
    · have hlo := hge_ER1_4 r hr4 hr11
      have hl : ([0, 8, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23] : List ℕ).getD r 0 = 12 + r := by
        interval_cases r <;> decide
      omega

end GolaySBDHHelpers

/-- Parameters and exact sub-block distance hierarchies of Type-I regular GRCs constructed from
the binary `[23, 12, 7]_2` and ternary `[11, 6, 5]_3` cyclic Golay codes and their `[24, 12, 8]_2`
and `[12, 6, 6]_3` parity extensions:
* Binary Golay (`G₁ = cyclicCodeOfGenPoly 23 golayBinGenPoly`,
  `m = 11 = kappaDeg golayBinCheckPoly`): `finrank = 12`, `hammingMinDist = 7` (`8` extended),
  and exact SBDH `(7, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22)` on `G₁` and
  `(8, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23)` on `extendedCode G₁` for all `1 ≤ r ≤ 11`.
* Ternary Golay (`G₂ = cyclicCodeOfGenPoly 11 golayTernGenPoly`,
  `m = 5 = kappaDeg golayTernCheckPoly`): `finrank = 6`, `hammingMinDist = 5` (`6` extended), and
  exact SBDH `(5, 7, 8, 9, 10)` on `G₂` and `(6, 8, 9, 10, 11)` on `extendedCode G₂` for all
  `1 ≤ r ≤ 5`. -/
theorem example4_golay_and_extended_golay_sbdh :
    let G₁ := TauCeti.cyclicCodeOfGenPoly 23 golayBinGenPoly
    let R₁ := regularTypeIGRC G₁ (TauCeti.cyclicShiftPerm 23) 11
    let ER₁ := regularTypeIGRC (extendedCode G₁) (extendedCyclicPerm 23) 11
    let G₂ := TauCeti.cyclicCodeOfGenPoly 11 golayTernGenPoly
    let R₂ := regularTypeIGRC G₂ (TauCeti.cyclicShiftPerm 11) 5
    let ER₂ := regularTypeIGRC (extendedCode G₂) (extendedCyclicPerm 11) 5
    golayBinGenPoly * golayBinCheckPoly = X ^ 23 - 1 ∧
      AtMostOneLinearFactor golayBinCheckPoly ∧ HasIrredFactorDegGeTwo golayBinCheckPoly ∧
      kappaDeg golayBinCheckPoly = 11 ∧ Module.finrank (ZMod 2) G₁ = 12 ∧
      (G₁ : Set (Fin 23 → ZMod 2)).hammingMinDist = 7 ∧
      (extendedCode G₁ : Set (Fin 24 → ZMod 2)).hammingMinDist = 8 ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 11 → subBlockMinDist R₁ r =
        ([0, 7, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22] : List ℕ).getD r 0) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 11 → subBlockMinDist ER₁ r =
        ([0, 8, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23] : List ℕ).getD r 0) ∧
      golayTernGenPoly * golayTernCheckPoly = X ^ 11 - 1 ∧
      AtMostOneLinearFactor golayTernCheckPoly ∧ HasIrredFactorDegGeTwo golayTernCheckPoly ∧
      kappaDeg golayTernCheckPoly = 5 ∧ Module.finrank (ZMod 3) G₂ = 6 ∧
      (G₂ : Set (Fin 11 → ZMod 3)).hammingMinDist = 5 ∧
      (extendedCode G₂ : Set (Fin 12 → ZMod 3)).hammingMinDist = 6 ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 5 →
        subBlockMinDist R₂ r = ([0, 5, 7, 8, 9, 10] : List ℕ).getD r 0) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 5 →
        subBlockMinDist ER₂ r = ([0, 6, 8, 9, 10, 11] : List ℕ).getD r 0) := by
  obtain ⟨hlin₁, hirr₁, hkap₁, hfin₁, hd_G₁, hd_eG₁, _⟩ := golayBinCode_params
  obtain ⟨hsbd_R₁, hsbd_ER₁⟩ := golay_R1_ER1_exact_sbdh
  have ht3 : (3 : (ZMod 3)[X]) = 0 ∧ (6 : (ZMod 3)[X]) = 0 :=
    ⟨by rw [← C_ofNat]; exact map_zero C, by rw [← C_ofNat]; exact map_zero C⟩
  let G₂ := TauCeti.cyclicCodeOfGenPoly 11 golayTernGenPoly
  let q₂ : (ZMod 3)[X] := X ^ 5 + X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2
  have hgh₂ : golayTernGenPoly * golayTernCheckPoly = X ^ 11 - 1 := sub_eq_zero.mp (by
    rw [golayTernGenPoly_def, golayTernCheckPoly_def]; ring_nf; simp [ht3.1, ht3.2])
  have hq₂_deg : q₂.natDegree = 5 := by dsimp only [q₂]; compute_degree!
  have hg₂_deg : golayTernGenPoly.natDegree = 5 := by rw [golayTernGenPoly_def]; compute_degree!
  have hq₂_irr : Irreducible q₂ := by
    refine irreducible_of_dvd_X_pow_sub_one_prime (N := 11) (by decide)
      ⟨golayTernGenPoly * (X - 1), by rw [← hgh₂, golayTernCheckPoly_def]; ring⟩
      (by dsimp only [q₂]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
          exact (show (1 + 1 + 2 * 1 + 1 + 2 : ZMod 3) = 1 from rfl) ▸ one_ne_zero)
      (by omega) fun d _ hd ↦ by rw [ZMod.card 3, hq₂_deg] at *; interval_cases d <;> decide
  have hchk₂_eq : golayTernCheckPoly = (X - C (1 : ZMod 3)) * q₂ := by
    rw [golayTernCheckPoly_def, C_1]
  obtain ⟨hlin₂, hirr₂, hkap₂_0⟩ := hchk₂_eq.symm ▸
    atMostOneLinearFactor_and_kappaDeg_of_linear_mul_irreducible (1 : ZMod 3) hq₂_irr (by omega)
  have hh₂_deg : golayTernCheckPoly.natDegree = 6 := by
    rw [hchk₂_eq, natDegree_mul (monic_X_sub_C 1).ne_zero hq₂_irr.ne_zero, natDegree_X_sub_C,
      hq₂_deg]
  have hfin₂ : Module.finrank (ZMod 3) G₂ = 6 := (finrank_cyclicCode_mul hgh₂).1.trans hh₂_deg
  let g₂C : ℕ → ZMod 3 := fun m ↦
    if m ∈ ([0, 1, 3] : List ℕ) then 2 else if m ∈ ([2, 5] : List ℕ) then 1 else 0
  have hg₂C : ∀ m : ℕ, golayTernGenPoly.coeff m = g₂C m := fun m ↦ by
    rcases lt_or_ge m 6 with hm | hm
    · interval_cases m <;> simp [golayTernGenPoly_def, g₂C, coeff_X_pow, coeff_X, coeff_ofNat_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (hg₂_deg ▸ hm)]
      exact (ite_eq_right_iff.mpr fun hm' ↦ by simp at hm'; omega).trans
        (ite_eq_right_iff.mpr fun hm' ↦ by simp at hm'; omega) |>.symm
  have hg₂_ev1 : -golayTernGenPoly.eval 1 = (1 : ZMod 3) := by
    rw [golayTernGenPoly_def]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]; rfl
  obtain ⟨hg₂_mon, hc₂_mem, hc₂_ne, hc₂_supp, hc₂_wt, hc₂_sum_eq⟩ :=
    genPoly_codeword_props (n := 11) (by decide) hg₂_deg g₂C hg₂C rfl (by decide)
  have hc₂_sum : ∑ i : Fin 11, TauCeti.polyToCodeword 11 golayTernGenPoly i ≠ 0 := by
    rw [hc₂_sum_eq]; intro h0; rw [h0, neg_zero] at hg₂_ev1; exact zero_ne_one hg₂_ev1
  let eb₂Nat : ℕ → ℕ → ZMod 3 := fun s j ↦ if j = 11 then 1 else if s ≤ j then g₂C (j - s) else 0
  have hext₂_ge6 : ∀ c ∈ G₂, c ≠ 0 → 6 ≤ hammingNorm (extendWord c) := fun c hc hc0 ↦ by
    have h3dvd : 3 ∣ hammingNorm (extendWord c) := by
      obtain ⟨u, hu⟩ := eq_sum_shift_basis_extendWord hgh₂ hh₂_deg g₂C hg₂C hg₂_ev1
        (extendWord_mem_extendedCode hc)
      rw [hu]; exact dvd_three_hammingNorm_of_ortho (ebNat := eb₂Nat) (by decide) u
    have hc_ge4 : 4 ≤ hammingNorm c := by
      by_contra hlt4; have := le_hammingNorm_of_checkPolySteps (m := 5) (n := 11) (d := 5)
        (by decide) hg₂_mon hg₂_deg ⟨golayTernCheckPoly, hgh₂.symm⟩ (fun i ↦ hg₂C i.1) (by decide)
        hc hc0 (by omega); omega
    have hew_eq := hammingNorm_extendWord c; split_ifs at hew_eq <;> omega
  obtain ⟨hd_G₂, hd_eG₂⟩ := hammingMinDist_and_extended_eq_of_ge hc₂_mem hc₂_ne
    (hc₂_wt.trans (by decide)) hc₂_sum hext₂_ge6
  let s₂ : ℕ → Bool := fun k ↦ decide (g₂C k ≠ 0)
  have hlast_t₂ : (∑ k : Fin 11, TauCeti.polyToCodeword 11 golayTernGenPoly k ≠ 0) ↔
      true = true := ⟨fun _ ↦ rfl, fun _ ↦ hc₂_sum⟩
  refine ⟨golayBinGenPoly_mul_checkPoly, hlin₁, hirr₁, hkap₁, hfin₁, hd_G₁, hd_eG₁,
    hsbd_R₁, hsbd_ER₁, hgh₂, hlin₂, hirr₂, hkap₂_0.trans hq₂_deg, hfin₂, hd_G₂, hd_eG₂,
    fun r hr1 hr5 ↦ ?_, fun r hr1 hr5 ↦ ?_⟩
  · have hge := subBlockMinDist_regularTypeIGRC_cyclic_ge hgh₂ hlin₂ hirr₂
      (hkap₂_0.trans hq₂_deg).symm.le hr1 hr5
    rw [ZMod.card 3] at hge
    change TauCeti.griesmerBound 3 r (G₂ : Set (Fin 11 → ZMod 3)).hammingMinDist ≤ _ at hge
    rw [hd_G₂] at hge
    have hs := subBlockMinDist_le_singleton_of_emb (m := 5) (TauCeti.cyclicShiftPerm 11) id
      Function.injective_id (fun _ ↦ rfl) (C₀ := G₂) (by rw [hfin₂]; decide) hr1 hr5
    have hsing : subBlockMinDist (regularTypeIGRC G₂ (TauCeti.cyclicShiftPerm 11) 5) r ≤ 5 + r :=
      by rw [hfin₂] at hs; omega
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · exact le_antisymm ((subBlockMinDist_cyclic_le_countP (m := 5) hc₂_mem hc₂_ne s₂ hc₂_supp
        [0] (by decide) (by decide) rfl (by decide)).trans (by decide))
        (le_of_eq_of_le (by simp [TauCeti.griesmerBound_def]) hge)
    · interval_cases r <;> exact (le_antisymm hsing
        (le_of_eq_of_le (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ]) hge)).trans
        (by decide)
  · have hge := subBlockMinDist_regularTypeIGRC_extendedCyclic_ge hgh₂ hlin₂ hirr₂
      (by rw [hd_eG₂, hd_G₂]) (hkap₂_0.trans hq₂_deg).symm.le hr1 hr5
    rw [ZMod.card 3] at hge
    change TauCeti.griesmerBound 3 r ((G₂ : Set (Fin 11 → ZMod 3)).hammingMinDist + 1) ≤ _ at hge
    rw [hd_G₂] at hge
    have hs := subBlockMinDist_le_singleton_of_emb (m := 5) (extendedCyclicPerm 11) Fin.castSucc
      (Fin.castSucc_injective 11) (extendedCyclicPerm_castSucc 11) (C₀ := extendedCode G₂)
      (by rw [finrank_extendedCode, hfin₂]; decide) hr1 hr5
    have hsing : subBlockMinDist (regularTypeIGRC (extendedCode G₂) (extendedCyclicPerm 11) 5) r ≤
        6 + r := by rw [finrank_extendedCode, hfin₂] at hs; omega
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · exact le_antisymm ((subBlockMinDist_extendedCyclic_le_countP (m := 5) hc₂_mem hc₂_ne s₂
        hc₂_supp true hlast_t₂ [0] (by decide) (by decide) rfl (by decide)).trans (by decide))
        (le_of_eq_of_le (by simp [TauCeti.griesmerBound_def]) hge)
    · interval_cases r <;> exact (le_antisymm hsing
        (le_of_eq_of_le (by simp [TauCeti.griesmerBound_def, Finset.sum_range_succ]) hge)).trans
        (by decide)

end Papers.arxiv_2511_15207
