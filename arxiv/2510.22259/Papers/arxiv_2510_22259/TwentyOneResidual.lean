module

public import Papers.arxiv_2510_22259.CodingTools
public import PaperLib.InformationTheory.Coding.BinaryHamming

import PaperLib.InformationTheory.Coding.BinaryMacWilliams
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
import TauCeti.InformationTheory.Coding.Weight.Enumerator

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Conghui Xie, Cunsheng Ding,
   "Infinitely many families of distance-optimal binary linear codes with respect to the sphere
   packing bound", arXiv:2510.22259 (v1), https://arxiv.org/abs/2510.22259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22259/README.md.
-/

/-!
# `[21, 12, 5]_2` Optimality Part I: Residual `ℋ_4`, Dual Vanishing, and MacWilliams Relation

This module develops Stages 1–4 of the proof that no binary `[21, 12, ≥ 6]` linear code exists
(Section 6 / Example 6.11 of `arXiv:2510.22259v1`):
1. Involution and Hamming-weight helpers (`even_hammingNorm_iff_sum_eq_zero`).
2. Properties of `binaryHammingCode 4`: dual nonzero weight `8` and spanning by weight-3 words.
3. Residual code identification `puncture D Z ≃ binaryHammingCode 4`, `1_{21} ∈ D^⊥`, dual weight
   symmetry `B_w(D^⊥) = B_{21-w}(D^⊥)`, and vanishing `B_1..B_5(D^⊥) = 0`.
4. Binary MacWilliams linear relation `21 * B_6(D^⊥) + 5 * B_7(D^⊥) + B_{10}(D^⊥) = 120`.
-/

public section

namespace Papers.arxiv_2510_22259

open Finset TauCeti

/-! ### 1. Involution and Hamming-weight helpers -/

section Helpers

/-- Complementing a binary vector flips its Hamming weight to `|ι| - wt(x)`. -/
lemma hammingNorm_add_one_eq_card_sub {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingNorm (x + 1) = Fintype.card ι - hammingNorm x := by
  have h1 : ∀ a : ZMod 2, (if a + 1 ≠ 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) = 1 := by
    decide
  have hsum : hammingNorm (x + 1) + hammingNorm x = Fintype.card ι := by
    simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ i : ι, ((if (x + 1) i ≠ 0 then 1 else 0) + (if x i ≠ 0 then 1 else 0))
        = ∑ _i : ι, 1 := Finset.sum_congr rfl fun i _ ↦ h1 (x i)
      _ = Fintype.card ι := by simp
  omega

/-- A single-coordinate binary vector has Hamming weight `1`. -/
lemma hammingNorm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single i (1 : ZMod 2) : ι → ZMod 2) = 1 := by
  rw [hammingNorm, ← Finset.card_singleton i]; congr 1; ext j
  by_cases hj : j = i <;> simp [hj]

/-- Sum of two distinct unit vectors over `ZMod 2` has Hamming weight `2`. -/
lemma hammingNorm_single_add_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    hammingNorm ((Pi.single i (1 : ZMod 2) : ι → ZMod 2) + Pi.single j 1) = 2 := by
  rw [hammingNorm]
  have hfilt : (Finset.univ.filter fun k : ι ↦
      ((Pi.single i (1 : ZMod 2) : ι → ZMod 2) +
        (Pi.single j (1 : ZMod 2) : ι → ZMod 2)) k ≠ 0) = {i, j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hij.symm]
  rw [hfilt, Finset.card_pair hij]

/-- Over `ZMod 2`, a vector has even Hamming weight iff its coordinate sum is `0`. -/
lemma even_hammingNorm_iff_sum_eq_zero {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    Even (hammingNorm x) ↔ ∑ i : ι, x i = 0 := by
  rw [sum_eq_cast_hammingNorm, ZMod.natCast_eq_zero_iff_even]

/-- A fixed-point-free involution reversing predicate `P` on `S` shows `#(S.filter P) * 2 = #S`. -/
lemma card_filter_half_of_involution {α : Type*}
    (S : Finset α) (P : α → Prop) [DecidablePred P] (f : α → α)
    (hfinv : ∀ a, f (f a) = a) (hS : ∀ a, a ∈ S ↔ f a ∈ S) (hP : ∀ a, P (f a) ↔ ¬ P a) :
    (S.filter P).card * 2 = S.card := by
  have hinj : ∀ a b, f a = f b → a = b := fun a b h ↦ by
    have := congrArg f h; rwa [hfinv, hfinv] at this
  have hbij : (S.filter P).card = (S.filter fun a ↦ ¬ P a).card :=
    Finset.card_bij (fun a _ ↦ f a)
      (fun a ha ↦ let h := Finset.mem_filter.mp ha
        Finset.mem_filter.mpr ⟨(hS a).mp h.1, fun hp ↦ ((hP a).mp hp) h.2⟩)
      (fun _ _ _ _ h ↦ hinj _ _ h)
      (fun a ha ↦ let h := Finset.mem_filter.mp ha
        ⟨f a, Finset.mem_filter.mpr ⟨(hS a).mp h.1, (hP a).mpr h.2⟩, hfinv a⟩)
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := P)
  omega

end Helpers

/-! ### 2. Binary Hamming code `ℋ_4`: dual weights `{0, 8}` and weight-3 span -/

section BinaryHammingProperties

/-- Linear evaluation map sending `a : Fin m → ZMod 2` to `(v ↦ a ⬝ᵥ v.1)` on `NonzeroBitVec m`. -/
def dotMap (m : ℕ) : (Fin m → ZMod 2) →ₗ[ZMod 2] (NonzeroBitVec m → ZMod 2) where
  toFun a v := a ⬝ᵥ v.1
  map_add' a b := by ext v; simp [add_dotProduct]
  map_smul' r a := by ext v; simp [smul_dotProduct]

/-- Evaluation formula for `dotMap`. -/
@[simp]
lemma dotMap_apply (m : ℕ) (a : Fin m → ZMod 2) (v : NonzeroBitVec m) :
    dotMap m a v = a ⬝ᵥ v.1 := by
  rfl

/-- `dotMap m` is injective. -/
lemma dotMap_injective {m : ℕ} : Function.Injective (dotMap m) := by
  rw [injective_iff_map_eq_zero]; intro a ha; ext i
  let v : NonzeroBitVec m :=
    ⟨Pi.single i (1 : ZMod 2), fun h ↦ one_ne_zero (by simpa using congrFun h i : (1 : ZMod 2) = 0)⟩
  have hv := congrFun ha v
  change a ⬝ᵥ (Pi.single i (1 : ZMod 2) : Fin m → ZMod 2) = 0 at hv
  rwa [dotProduct_single, mul_one] at hv

/-- `(binaryHammingCode m).euclideanDual` is the range of `dotMap m`. -/
lemma mem_euclideanDual_binaryHammingCode_iff {m : ℕ} {w : NonzeroBitVec m → ZMod 2} :
    w ∈ (binaryHammingCode m).euclideanDual ↔ ∃ a : Fin m → ZMod 2, dotMap m a = w := by
  have hgen : LinearCode.IsGeneratorMatrix (binaryHammingCode m).euclideanDual
      (hammingParityCheckMatrix m) :=
    LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp
      (isParityCheckMatrix_binaryHammingCode m)
  rw [LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_def] at hgen
  rw [← hgen, LinearMap.mem_range]
  refine exists_congr fun a ↦ ?_
  rw [show (hammingParityCheckMatrix m).vecMulLinear a = dotMap m a by
    ext v; simp [Matrix.vecMul, dotProduct, hammingParityCheckMatrix_apply]]

/-- Every nonzero codeword `dotMap m a` of the simplex dual has Hamming weight `2 ^ (m - 1)`. -/
lemma hammingNorm_dotMap {m : ℕ} (hm : 1 ≤ m) {a : Fin m → ZMod 2} (ha : a ≠ 0) :
    hammingNorm (dotMap m a) = 2 ^ (m - 1) := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  have hflip : ∀ d : ZMod 2, d + 1 ≠ 0 ↔ ¬ d ≠ 0 := by decide
  have hhalf := card_filter_half_of_involution (Finset.univ : Finset (Fin m → ZMod 2))
    (fun x ↦ a ⬝ᵥ x ≠ 0) (fun x ↦ x + Pi.single i₀ 1)
    (fun x ↦ by ext j; simp [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero])
    (fun _ ↦ by simp)
    (fun x ↦ by
      rw [dotProduct_add, dotProduct_single, zmod2_ne_zero_iff.mp hi₀, mul_one]; exact hflip _)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hhalf
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one, mul_comm]
  have hScard : (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ a ⬝ᵥ x ≠ 0).card = 2 ^ (m - 1) := by
    omega
  rw [← hScard, hammingNorm]
  refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ NonzeroBitVec.ext h)
    (fun x hx ↦ ⟨⟨x, fun h0 ↦ (Finset.mem_filter.mp hx).2 (by simp [h0])⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  simpa using (Finset.mem_filter.mp hv).2

/-- Every word in `(binaryHammingCode 4).euclideanDual` is `0` or has weight `8`. -/
lemma hammingNorm_mem_euclideanDual_binaryHammingCode_four
    {w : NonzeroBitVec 4 → ZMod 2} (hw : w ∈ (binaryHammingCode 4).euclideanDual) :
    w = 0 ∨ hammingNorm w = 8 := by
  obtain ⟨a, rfl⟩ := mem_euclideanDual_binaryHammingCode_iff.mp hw
  by_cases ha : a = 0
  · subst ha; left; ext v; simp
  · right; simpa using hammingNorm_dotMap (m := 4) (by decide) ha

private lemma exists_weight_three_pivot {m : ℕ} (v : NonzeroBitVec m) (hv2 : 2 ≤ hammingNorm v.1) :
    ∃ w ∈ binaryHammingCode m, hammingNorm w = 3 ∧ w v = 1 ∧
      ∀ u : NonzeroBitVec m, u ≠ v → w u ≠ 0 → hammingNorm u.1 < hammingNorm v.1 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, v.1 i₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; exact v.2 (funext hnone)
  let e₀ : Fin m → ZMod 2 := Pi.single i₀ 1
  let u₀ : Fin m → ZMod 2 := v.1 + e₀
  have hu₀_wt : hammingNorm u₀ + 1 = hammingNorm v.1 := by
    have hsplit := hammingNorm_add_add_two_mul_card_support_inter v.1 e₀
    have hinter : (Finset.univ.filter fun j : Fin m ↦ v.1 j ≠ 0 ∧ e₀ j ≠ 0) = {i₀} := by
      ext j; by_cases hj : j = i₀ <;> simp [e₀, hj, hi₀]
    rw [hinter, Finset.card_singleton, hammingNorm_single_one] at hsplit
    change hammingNorm u₀ + 2 * 1 = hammingNorm v.1 + 1 at hsplit; omega
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hu₀_wt; omega
  let ve₀ : NonzeroBitVec m :=
    ⟨e₀, fun h ↦ one_ne_zero (by simpa [e₀] using congrFun h i₀ : (1 : ZMod 2) = 0)⟩
  let vu₀ : NonzeroBitVec m := ⟨u₀, hu₀_ne⟩
  have hv_ve₀ : v ≠ ve₀ := fun h ↦ by
    have h1 := congrArg (fun z : NonzeroBitVec m ↦ hammingNorm z.1) h
    simp [ve₀, e₀, hammingNorm_single_one] at h1; omega
  have hv_vu₀ : v ≠ vu₀ := fun h ↦ by
    have h1 := congrArg (fun z : NonzeroBitVec m ↦ hammingNorm z.1) h
    change hammingNorm v.1 = hammingNorm u₀ at h1; omega
  have hve₀_vu₀ : ve₀ ≠ vu₀ := fun h ↦ by
    have h1 := congrFun (congrArg Subtype.val h) i₀
    have hsum0 : u₀ i₀ = 0 := by
      simp only [u₀, e₀, Pi.add_apply, Pi.single_eq_same, zmod2_ne_zero_iff.mp hi₀]; decide
    change e₀ i₀ = u₀ i₀ at h1; rw [hsum0] at h1; simp [e₀] at h1
  let w : NonzeroBitVec m → ZMod 2 := Pi.single v 1 + Pi.single ve₀ 1 + Pi.single vu₀ 1
  have hw_mem : w ∈ binaryHammingCode m := by
    rw [mem_binaryHammingCode_iff]; simp only [w, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hs (z : NonzeroBitVec m) :
        ∑ t : NonzeroBitVec m, (Pi.single z (1 : ZMod 2) : NonzeroBitVec m → ZMod 2) t • t.1 =
          z.1 := by
      rw [Fintype.sum_eq_single z] <;> simp +contextual
    rw [hs v, hs ve₀, hs vu₀]; ext j; simp only [ve₀, vu₀, u₀, e₀, Pi.add_apply, Pi.zero_apply]
    have hz : ∀ x y : ZMod 2, x + y + (x + y) = 0 := by decide
    exact hz (v.1 j) (e₀ j)
  have hw_wt : hammingNorm w = 3 := by
    rw [hammingNorm]
    have hfilt : (Finset.univ.filter fun t : NonzeroBitVec m ↦ w t ≠ 0) = {v, ve₀, vu₀} := by
      ext t; simp only [w, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        Pi.single_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases htv : t = v <;> by_cases hte : t = ve₀ <;> by_cases htu : t = vu₀ <;>
        simp [htv, hte, htu, hv_ve₀, hv_ve₀.symm, hv_vu₀, hv_vu₀.symm, hve₀_vu₀, hve₀_vu₀.symm]
    rw [hfilt, Finset.card_insert_of_notMem, Finset.card_pair hve₀_vu₀]
    simp [hv_ve₀, hv_vu₀]
  refine ⟨w, hw_mem, hw_wt, by simp [w, hv_ve₀.symm, hv_vu₀.symm], fun z hzv hzw ↦ ?_⟩
  by_cases hze : z = ve₀
  · subst hze; change hammingNorm e₀ < hammingNorm v.1; rw [hammingNorm_single_one]; omega
  · by_cases hzu : z = vu₀
    · subst hzu; change hammingNorm u₀ < hammingNorm v.1; omega
    · exact absurd (by simp [w, hzv, hze, hzu]) hzw

private lemma binaryHammingCode_eq_span_weight_three (m : ℕ) :
    binaryHammingCode m =
      Submodule.span (ZMod 2) {y ∈ binaryHammingCode m | hammingNorm y = 3} := by
  classical
  let W : LinearCode (ZMod 2) (NonzeroBitVec m) :=
    Submodule.span (ZMod 2) {y ∈ binaryHammingCode m | hammingNorm y = 3}
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hy ↦ hy.1)
  have hind : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ binaryHammingCode m,
      (∀ v : NonzeroBitVec m, k < hammingNorm v.1 → x v = 0) → x ∈ W := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with hk1 | hk_gt
      · have hk0 : k = 0 := by omega
        subst hk0; intro x hx hvan
        have hx0 : x = 0 := by
          ext v; by_cases hv : 1 < hammingNorm v.1
          · exact hvan v hv
          · have hv1 : hammingNorm v.1 = 1 := by
              have hpos : 0 < hammingNorm v.1 := (hammingNorm_pos_iff (x := v.1)).mpr v.2; omega
            obtain ⟨i, hi⟩ := eq_single_of_hammingNorm_eq_one hv1
            have hsum := congrFun (mem_binaryHammingCode_iff.mp hx) i
            rw [Finset.sum_apply, Pi.zero_apply] at hsum
            have hsingle : ∑ z : NonzeroBitVec m, (x z • z.1) i = x v := by
              rw [Finset.sum_eq_single v]
              · simp [hi]
              · intro z _ hzv; by_cases hz1 : 1 < hammingNorm z.1
                · simp [hvan z hz1]
                · have hzw1 : hammingNorm z.1 = 1 := by
                    have hpos : 0 < hammingNorm z.1 := (hammingNorm_pos_iff (x := z.1)).mpr z.2
                    omega
                  obtain ⟨j, hj⟩ := eq_single_of_hammingNorm_eq_one hzw1
                  have hij : j ≠ i :=
                    fun hjeq ↦ hzv (NonzeroBitVec.ext (hj.trans (hjeq ▸ hi.symm)))
                  simp [hj, hij]
              · intro hm; exact absurd (Finset.mem_univ v) hm
            rwa [hsingle] at hsum
        rw [hx0]; exact W.zero_mem
      · intro x hx hvan
        have hstep : ∀ n : ℕ, ∀ y ∈ binaryHammingCode m,
            (∀ v : NonzeroBitVec m, k + 1 < hammingNorm v.1 → y v = 0) →
            (Finset.univ.filter fun v : NonzeroBitVec m ↦
              y v ≠ 0 ∧ hammingNorm v.1 = k + 1).card = n → y ∈ W := by
          intro n; induction n with
          | zero =>
            intro y hy hyvan hcard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
            refine ih (by omega) y hy fun v hv ↦ ?_
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hv) with hvk | hvgt
            · exact not_not.mp fun hne ↦ hcard (Finset.mem_univ v) ⟨hne, hvk.symm⟩
            · exact hyvan v hvgt
          | succ n ihn =>
            intro y hy hyvan hcard
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos n)
            obtain ⟨hyv, hvwt⟩ := (Finset.mem_filter.mp hv).2
            obtain ⟨w, hwC, hwwt, hwv, hwlt⟩ := exists_weight_three_pivot v (by omega)
            have hy'van : ∀ u : NonzeroBitVec m, k + 1 < hammingNorm u.1 → (y - w) u = 0 := by
              intro u hu; have huv : u ≠ v := fun heq ↦ by rw [heq, hvwt] at hu; omega
              have hwu0 : w u = 0 := by_contra fun hne ↦ by have := hwlt u huv hne; omega
              simp [hyvan u hu, hwu0]
            have hfilt : (Finset.univ.filter fun u : NonzeroBitVec m ↦
                  (y - w) u ≠ 0 ∧ hammingNorm u.1 = k + 1) =
                (Finset.univ.filter fun u : NonzeroBitVec m ↦
                  y u ≠ 0 ∧ hammingNorm u.1 = k + 1).erase v := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                Pi.sub_apply]
              by_cases huv : u = v
              · subst huv; simp [zmod2_ne_zero_iff.mp hyv, hwv]
              · by_cases huwt : hammingNorm u.1 = k + 1
                · have hwu0 : w u = 0 := by_contra fun hne ↦ by have := hwlt u huv hne; omega
                  simp [huv, huwt, hwu0]
                · simp [huv, huwt]
            have hy'W := ihn (y - w) ((binaryHammingCode m).sub_mem hy hwC) hy'van
              (by rw [hfilt, Finset.card_erase_of_mem hv, hcard]; omega)
            simpa [sub_add_cancel] using W.add_mem hy'W (Submodule.subset_span ⟨hwC, hwwt⟩)
        exact hstep _ x hx hvan rfl
  intro x hx; refine hind (max 1 m) (le_max_left 1 m) x hx fun v hv ↦ ?_
  have hle : hammingNorm v.1 ≤ m := by
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := v.1))
  omega

end BinaryHammingProperties

/-! ### 3. Steps 1–3: Residual code, parity check, `1_{21} ∈ D^⊥`, and `B_1..B_5 = 0` -/

section ResidualAndDualVanishing

/-- A `[21, 12, ≥ 6]_2` code `D` has a weight-6 word `c` whose zero-locus residual code is
isometric to `binaryHammingCode 4`. -/
lemma exists_residual_equiv (D : LinearCode (ZMod 2) (Fin 21))
    (hdim : Module.finrank (ZMod 2) D = 12)
    (hd6 : 6 ≤ (D : Set (Fin 21 → ZMod 2)).hammingMinDist) :
    ∃ c ∈ D, c ≠ 0 ∧ hammingNorm c = 6 ∧
      ∃ e : ({i : Fin 21 | c i = 0} : Set (Fin 21)) ≃ NonzeroBitVec 4,
        puncture D {i : Fin 21 | c i = 0} = reindex (binaryHammingCode 4) e := by
  classical
  have hsp : Fintype.card (ZMod 2) ^ (Fintype.card (Fin 21) - Module.finrank (ZMod 2) D) <
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 21)) 3 := by
    rw [ZMod.card, Fintype.card_fin, hdim, hammingBallVolume_two_three]; decide
  have hd_eq : (D : Set (Fin 21 → ZMod 2)).hammingMinDist = 6 :=
    le_antisymm (hammingMinDist_le_two_mul_of_lt_hammingBallVolume D 3 hsp) hd6
  have hDne : D ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨c, hcD, hc0, hcwt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (toAddSubgroup_ne_bot hDne)
  change c ∈ D at hcD
  change hammingNorm c = (D : Set (Fin 21 → ZMod 2)).hammingMinDist at hcwt
  rw [hd_eq] at hcwt
  let Z : Set (Fin 21) := {i : Fin 21 | c i = 0}
  let R : LinearCode (ZMod 2) Z := puncture D Z
  have hcardZ : Fintype.card Z = 15 :=
    (card_zeroLocus_eq c).trans (by rw [Fintype.card_fin, hcwt])
  have hdimR_add := finrank_puncture_zeroLocus_add_one D hcD hc0 (by rw [hd_eq, hcwt]; decide)
  have hdimR : Module.finrank (ZMod 2) R = 11 := by
    change Module.finrank (ZMod 2) R + 1 = Module.finrank (ZMod 2) D at hdimR_add; omega
  have hR_wt : ∀ y ∈ R, y ≠ 0 → 3 ≤ hammingNorm y := fun y hy hy0 ↦ by
    have hres := two_mul_hammingMinDist_le_residual D hcD hy hy0
    rw [hd_eq, hcwt] at hres; omega
  obtain ⟨H₀, hH₀_pcm, _⟩ := LinearCode.exists_isParityCheckMatrix R
  have hcodim : Fintype.card Z - Module.finrank (ZMod 2) R = 4 := by omega
  let H : Matrix (Fin 4) Z (ZMod 2) := H₀.submatrix (Fin.cast hcodim.symm) id
  have hH_pcm : R.IsParityCheckMatrix H := by
    rw [LinearCode.isParityCheckMatrix_iff_mem] at hH₀_pcm ⊢
    intro y; rw [hH₀_pcm y]
    refine ⟨fun hy ↦ by ext r; exact congrFun hy (Fin.cast hcodim.symm r), fun hy ↦ ?_⟩
    ext r
    simpa [H, Matrix.mulVec, dotProduct] using congrFun hy (Fin.cast hcodim r)
  let col : Z → (Fin 4 → ZMod 2) := fun j r ↦ H r j
  have hcol_ne : ∀ j : Z, col j ≠ 0 := fun j h0 ↦ by
    let y : Z → ZMod 2 := Pi.single j 1
    have hyH : H.mulVec y = 0 := by
      ext r; change (∑ k : Z, H r k * y k) = 0
      rw [Fintype.sum_eq_single j (fun k hk ↦ by simp [y, hk])]; simpa [y] using congrFun h0 r
    have h3 := hR_wt y (((LinearCode.isParityCheckMatrix_iff_mem).mp hH_pcm y).mpr hyH)
      (fun h ↦ one_ne_zero (by simpa [y] using congrFun h j : (1 : ZMod 2) = 0))
    rw [hammingNorm_single_one] at h3; omega
  have hcol_inj : Function.Injective col := fun j₁ j₂ heq ↦ by
    by_contra hne
    let y : Z → ZMod 2 := (Pi.single j₁ (1 : ZMod 2) : Z → ZMod 2) + Pi.single j₂ 1
    have hyH : H.mulVec y = 0 := by
      ext r; change (∑ k : Z, H r k * y k) = 0
      simp only [y, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [Fintype.sum_eq_single j₁ (fun k hk ↦ by simp [hk]),
        Fintype.sum_eq_single j₂ (fun k hk ↦ by simp [hk])]
      simp only [Pi.single_eq_same, mul_one]
      change col j₁ r + col j₂ r = 0; rw [heq, CharTwo.add_self_eq_zero]
    have hy0 : y ≠ 0 := fun h0 ↦ by have hval := congrFun h0 j₁; simp [y, hne] at hval
    have h3 := hR_wt y (((LinearCode.isParityCheckMatrix_iff_mem).mp hH_pcm y).mpr hyH) hy0
    rw [hammingNorm_single_add_single hne] at h3; omega
  let e : Z ≃ NonzeroBitVec 4 := Equiv.ofBijective (fun j ↦ ⟨col j, hcol_ne j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hcol_inj (congrArg Subtype.val h), by rw [hcardZ, card_nonzeroBitVec]; decide⟩)
  refine ⟨c, hcD, hc0, hcwt, e, ?_⟩
  ext y; rw [(LinearCode.isParityCheckMatrix_iff_mem).mp hH_pcm y, mem_reindex]
  have hH_sum : H.mulVec y = ∑ v : NonzeroBitVec 4, y (e.symm v) • v.1 := by
    rw [← e.sum_comp]; ext r
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hej : (e j).1 = col j := rfl
    rw [hej, mul_comm]
  constructor
  · intro hy0
    exact ⟨y ∘ e.symm, mem_binaryHammingCode_iff.mpr (by simpa [← hH_sum] using hy0),
      fun j ↦ by simp⟩
  · rintro ⟨x, hx, hxy⟩
    have hx_eq : ∀ v : NonzeroBitVec 4, y (e.symm v) = x v := fun v ↦ by
      simpa using (hxy (e.symm v)).symm
    rw [hH_sum]; simp_rw [hx_eq]; exact mem_binaryHammingCode_iff.mp hx

/-- Since the residual code is spanned by weight-3 words, every codeword in `D` is even, so
`1_{21} ∈ D.euclideanDual`. -/
lemma one_mem_euclideanDual_of_residual_hamming
    {D : LinearCode (ZMod 2) (Fin 21)} {c : Fin 21 → ZMod 2}
    (hcD : c ∈ D) (hcwt : hammingNorm c = 6)
    (hd6 : 6 ≤ (D : Set (Fin 21 → ZMod 2)).hammingMinDist)
    (e : ({i : Fin 21 | c i = 0} : Set (Fin 21)) ≃ NonzeroBitVec 4)
    (hR : puncture D {i : Fin 21 | c i = 0} = reindex (binaryHammingCode 4) e) :
    (1 : Fin 21 → ZMod 2) ∈ D.euclideanDual := by
  classical
  let Z : Set (Fin 21) := {i : Fin 21 | c i = 0}
  let R : LinearCode (ZMod 2) Z := puncture D Z
  rw [← BinaryCode.isEven_iff_one_mem_euclideanDual, BinaryCode.isEven_iff]
  have hker_even : ∀ x ∈ D, (∀ j : Z, x j.1 = 0) → ∑ i : Fin 21, x i = 0 := by
    intro x hxD hxZ
    have hsum : hammingNorm x + hammingNorm (x + c) = hammingNorm c := by
      have h1 : ∀ a : ZMod 2, (if a ≠ 0 then 1 else 0) + (if a + 1 ≠ 0 then 1 else 0) = 1 := by
        decide
      simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hci : c i = 0
      · simp [hci, hxZ ⟨i, hci⟩]
      · have hci1 : c i = 1 := zmod2_ne_zero_iff.mp hci
        simp only [Pi.add_apply, hci1]
        exact h1 (x i)
    have hcases : x = 0 ∨ x + c = 0 := by
      by_contra hboth; push Not at hboth
      have h1 := hd6.trans (Set.hammingMinDist_le_hammingNorm D.zero_mem hxD hboth.1)
      have h2 :=
        hd6.trans (Set.hammingMinDist_le_hammingNorm D.zero_mem (D.add_mem hxD hcD) hboth.2)
      omega
    rcases hcases with rfl | hxc
    · simp
    · have hxeq : x = c := by
        ext i; have hi := congrFun hxc i; rw [Pi.add_apply, Pi.zero_apply] at hi
        rcases zmod2_eq_zero_or_one (x i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (c i) with h2 | h2 <;> simp_all
      rw [hxeq]
      exact (even_hammingNorm_iff_sum_eq_zero c).mp (by rw [hcwt]; decide)
  let EvenLift (y : Z → ZMod 2) : Prop :=
    ∃ x ∈ D, (∀ j : Z, x j.1 = y j) ∧ ∑ i : Fin 21, x i = 0
  have hR_wt3 : ∀ y : Z → ZMod 2, y ∈ R → hammingNorm y = 3 → EvenLift y := by
    intro y hyR hywt
    obtain ⟨x, hxD, hxy, hsum⟩ := exists_lift_sum_hammingNorm_eq D c hyR
    have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hywt; omega
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
    have hx0 : x ≠ 0 := fun h ↦ hj ((hxy j).symm.trans (congrFun h j))
    have hxc0 : x + c ≠ 0 := fun h ↦ hj (by
      have h0 := congrFun h j
      rw [Pi.add_apply, Pi.zero_apply, show c j.1 = 0 from j.2, add_zero] at h0
      exact (hxy j).symm.trans h0)
    have h1 := hd6.trans (Set.hammingMinDist_le_hammingNorm D.zero_mem hxD hx0)
    have h2 := hd6.trans (Set.hammingMinDist_le_hammingNorm D.zero_mem (D.add_mem hxD hcD) hxc0)
    have hxwt : hammingNorm x = 6 := by omega
    exact ⟨x, hxD, hxy, (even_hammingNorm_iff_sum_eq_zero x).mp (by rw [hxwt]; decide)⟩
  have hR_lift : ∀ y ∈ R, EvenLift y := by
    intro y hyR
    have hw : y ∘ e.symm ∈ binaryHammingCode 4 := by
      dsimp only [R] at hyR; rw [hR, mem_reindex] at hyR
      obtain ⟨w, hwC, hwy⟩ := hyR
      have heq : y ∘ e.symm = w := funext fun v ↦ by simpa using (hwy (e.symm v)).symm
      rwa [heq]
    rw [binaryHammingCode_eq_span_weight_three 4] at hw
    have hcomp : EvenLift ((y ∘ e.symm) ∘ e) := by
      refine Submodule.span_induction (p := fun w _ ↦ EvenLift (w ∘ e)) ?_ ?_ ?_ ?_ hw
      · rintro w ⟨hwC, hwwt⟩
        refine hR_wt3 (w ∘ e) ?_ ?_
        · dsimp only [R]; rw [hR, mem_reindex]; exact ⟨w, hwC, fun _ ↦ rfl⟩
        · change hammingNorm (w ∘ e) = 3; rwa [e.hammingNorm_comp]
      · exact ⟨0, D.zero_mem, fun _ ↦ rfl, by simp⟩
      · rintro w₁ w₂ _ _ ⟨x₁, hx1, hxy1, hs1⟩ ⟨x₂, hx2, hxy2, hs2⟩
        refine ⟨x₁ + x₂, D.add_mem hx1 hx2, fun j ↦ by simp [hxy1 j, hxy2 j], ?_⟩
        simp [Finset.sum_add_distrib, hs1, hs2]
      · rintro r w _ ⟨x, hx, hxy, hs⟩
        refine ⟨r • x, D.smul_mem r hx, fun j ↦ by simp [hxy j], ?_⟩
        simp [← Finset.mul_sum, hs]
    have hy_eq : (y ∘ e.symm) ∘ e = y := funext fun j ↦ by simp
    rwa [hy_eq] at hcomp
  intro x hxD
  obtain ⟨x', hx'D, hxx', hsx'⟩ :=
    hR_lift (Z.domRestrict x) (mem_puncture.mpr ⟨x, hxD, fun _ ↦ rfl⟩)
  have hdiff := hker_even (x - x') (D.sub_mem hxD hx'D) fun j ↦ by
    change x j.1 - x' j.1 = 0; rw [hxx' j]; exact sub_self _
  have hsum_eq : ∑ i : Fin 21, x i = ∑ i : Fin 21, (x - x') i + ∑ i : Fin 21, x' i := by
    simp [Finset.sum_sub_distrib]
  have hxsum : ∑ i : Fin 21, x i = 0 := by rw [hsum_eq, hdiff, hsx', add_zero]
  exact (even_hammingNorm_iff_sum_eq_zero x).mpr hxsum

/-- Weight symmetry `B_w(D^⊥) = B_{21 - w}(D^⊥)` when `1_{21} ∈ D^⊥`. -/
lemma weightDistribution_euclideanDual_symm
    {D : LinearCode (ZMod 2) (Fin 21)} (h1 : (1 : Fin 21 → ZMod 2) ∈ D.euclideanDual)
    {w : ℕ} (hw : w ≤ 21) :
    (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution w =
      (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution (21 - w) := by
  rw [Set.weightDistribution_def, Set.weightDistribution_def]
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨y.1 + 1, D.euclideanDual.add_mem y.2.1 h1, by
        rw [hammingNorm_add_one_eq_card_sub, Fintype.card_fin, y.2.2]⟩
      invFun := fun y ↦ ⟨y.1 + 1, D.euclideanDual.add_mem y.2.1 h1, by
        rw [hammingNorm_add_one_eq_card_sub, Fintype.card_fin, y.2.2]; omega⟩
      left_inv := fun y ↦ Subtype.ext (by ext i; simp [add_assoc, CharTwo.add_self_eq_zero])
      right_inv := fun y ↦ Subtype.ext (by ext i; simp [add_assoc, CharTwo.add_self_eq_zero]) }

/-- Dual weights `1 ≤ b ≤ 5` vanish for any `[21, 12, ≥ 6]_2` code via coset injection on a
20-coordinate punctured code. -/
lemma weightDistribution_euclideanDual_eq_zero_of_one_le_le_five
    (D : LinearCode (ZMod 2) (Fin 21))
    (hdim : Module.finrank (ZMod 2) D = 12)
    (hd6 : 6 ≤ (D : Set (Fin 21 → ZMod 2)).hammingMinDist)
    {b : ℕ} (hb1 : 1 ≤ b) (hb5 : b ≤ 5) :
    (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution b = 0 := by
  classical
  by_contra hne
  obtain ⟨y, hyD, hywt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
  change y ∈ D.euclideanDual at hyD
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 21, y i₀ = 0 := by
    by_contra hall; push Not at hall
    have h21 : hammingNorm y = 21 := by
      rw [hammingNorm, show (Finset.univ.filter fun i : Fin 21 ↦ y i ≠ 0) = Finset.univ by
        ext i; simp [hall i], Finset.card_univ, Fintype.card_fin]
    omega
  let J := ({i₀}ᶜ : Set (Fin 21))
  have hcardJ : Fintype.card J = 20 := by
    change Fintype.card {i : Fin 21 // ¬ i ∈ ({i₀} : Set (Fin 21))} = 20
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let E : LinearCode (ZMod 2) J := punctureAt D i₀
  have hdimE : Module.finrank (ZMod 2) E = 12 := by
    rw [finrank_punctureAt_eq D i₀ (by omega), hdim]
  have hdE : 5 ≤ (E : Set (J → ZMod 2)).hammingMinDist := by
    have := hammingMinDist_le_hammingMinDist_punctureAt_add_one D i₀; dsimp only [E]; omega
  let y' : J → ZMod 2 := fun j ↦ y j.1
  have hy'_wt : hammingNorm y' = b := by
    have hsplit := hammingNorm_eq_domRestrict_add_domRestrict_compl ({i₀}ᶜ : Set (Fin 21)) y
    have h2 : (({i₀}ᶜ : Set (Fin 21))ᶜ).domRestrict y = 0 := by
      ext ⟨i, hi⟩; have : i = i₀ := by simpa using hi
      change y i = 0; rw [this, hi₀]
    rw [h2, hammingNorm_zero, add_zero] at hsplit; exact hsplit.symm.trans hywt
  have hy'0 : y' ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hy'_wt; omega
  let H₀ : LinearCode (ZMod 2) J := (Submodule.span (ZMod 2) {y'}).euclideanDual
  have hEH₀ : E ≤ H₀ := fun v hv ↦ by
    rw [Submodule.mem_euclideanDual_span]; rintro _ rfl
    obtain ⟨x, hxD, hxv⟩ := mem_punctureAt.mp hv
    have hsum_eq : y' ⬝ᵥ v = x ⬝ᵥ y := by
      symm; rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype (· ∈ ({i₀}ᶜ : Set (Fin 21)))]
      have hsingle : ∑ i : {i : Fin 21 // ¬ i ∈ ({i₀}ᶜ : Set (Fin 21))}, x i.1 * y i.1 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hieq : i.1 = i₀ := by simpa using i.2
          rw [hieq, hi₀, mul_zero]
      rw [hsingle, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [y', hxv j, mul_comm]
    rw [hsum_eq, Submodule.mem_euclideanDual.mp hyD x hxD]
  have hdimH₀ : Module.finrank (ZMod 2) H₀ = 19 := by
    have hadd := Submodule.finrank_add_finrank_euclideanDual (Submodule.span (ZMod 2) {y'})
    rw [finrank_span_singleton hy'0, hcardJ] at hadd
    change 1 + Module.finrank (ZMod 2) H₀ = 20 at hadd; omega
  let E' : Submodule (ZMod 2) H₀ := E.comap H₀.subtype
  have hdimE' : Module.finrank (ZMod 2) E' = 12 := by
    have hsub := Submodule.map_comap_subtype H₀ E
    rw [← Submodule.finrank_map_subtype_eq, hsub, inf_of_le_right hEH₀, hdimE]
  have hcardQ : Nat.card (H₀ ⧸ E') = 128 := by
    have hq := Submodule.finrank_quotient_add_finrank E'
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),
      show Module.finrank (ZMod 2) (H₀ ⧸ E') = 7 by omega, Nat.card_zmod]; decide
  let B : Finset J := Finset.univ.filter fun j : J ↦ y' j ≠ 0
  let A : Finset J := Finset.univ.filter fun j : J ↦ y' j = 0
  have hBcard : B.card = b := hy'_wt
  have hAcard : A.card = 20 - b := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset J))
      (p := fun j ↦ y' j = 0)
    rw [Finset.card_univ, hcardJ] at hsum; change A.card + B.card = 20 at hsum; omega
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB ↦
    (Finset.mem_filter.mp hjB).2 (Finset.mem_filter.mp hjA).2
  let T : Finset (Finset J) := {∅} ∪ A.powersetCard 1 ∪ A.powersetCard 2 ∪ B.powersetCard 2
  have hT_card : T.card = 1 + (20 - b) + (20 - b).choose 2 + b.choose 2 := by
    have hd01 : Disjoint ({∅} : Finset (Finset J)) (A.powersetCard 1) :=
      Finset.disjoint_left.mpr fun s h0 h1 ↦ by
        rw [Finset.mem_singleton.mp h0] at h1; simp at h1
    have hd01_2 : Disjoint ({∅} ∪ A.powersetCard 1) (A.powersetCard 2) :=
      Finset.disjoint_left.mpr fun s h01 h2 ↦ by
        have hc2 := (Finset.mem_powersetCard.mp h2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · rw [Finset.mem_singleton.mp h0] at hc2; simp at hc2
        · have := (Finset.mem_powersetCard.mp h1).2; omega
    have hd012_3 : Disjoint ({∅} ∪ A.powersetCard 1 ∪ A.powersetCard 2) (B.powersetCard 2) :=
      Finset.disjoint_left.mpr fun s h012 h3 ↦ by
        obtain ⟨hsB, hc2⟩ := Finset.mem_powersetCard.mp h3
        rcases Finset.mem_union.mp h012 with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · rw [Finset.mem_singleton.mp h0] at hc2; simp at hc2
          · have := (Finset.mem_powersetCard.mp h1).2; omega
        · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
          exact Finset.disjoint_left.mp hAB_disj ((Finset.mem_powersetCard.mp h2).1 hj) (hsB hj)
    simp only [T, Finset.card_union_of_disjoint hd012_3, Finset.card_union_of_disjoint hd01_2,
      Finset.card_union_of_disjoint hd01, Finset.card_singleton, Finset.card_powersetCard,
      hAcard, hBcard, Nat.choose_one_right]
  have hT_spec : ∀ s ∈ T, s.card ≤ 2 ∧ Even (s ∩ B).card := fun s hs ↦ by
    have hdisj_empty : ∀ {s : Finset J}, s ⊆ A → (s ∩ B).card = 0 := fun hsA ↦ by
      rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr fun j hj hjB ↦
        Finset.disjoint_left.mp hAB_disj (hsA hj) hjB), Finset.card_empty]
    rcases Finset.mem_union.mp hs with hs012 | hs3
    · rcases Finset.mem_union.mp hs012 with hs01 | hs2
      · rcases Finset.mem_union.mp hs01 with hs0 | hs1
        · rw [Finset.mem_singleton.mp hs0]; simp
        · obtain ⟨hsA, hc1⟩ := Finset.mem_powersetCard.mp hs1
          rw [hdisj_empty hsA, hc1]; exact ⟨by decide, Even.zero⟩
      · obtain ⟨hsA, hc2⟩ := Finset.mem_powersetCard.mp hs2
        rw [hdisj_empty hsA, hc2]; exact ⟨by decide, Even.zero⟩
    · obtain ⟨hsB, hc2⟩ := Finset.mem_powersetCard.mp hs3
      rw [Finset.inter_eq_left.mpr hsB, hc2]; exact ⟨by decide, by decide⟩
  let indic : Finset J → (J → ZMod 2) := fun s j ↦ if j ∈ s then 1 else 0
  have hindic_inj : Function.Injective indic := fun s₁ s₂ h ↦ by
    ext j; have hj := congrFun h j
    by_cases h1 : j ∈ s₁ <;> by_cases h2 : j ∈ s₂ <;> simp [indic, h1, h2] at hj ⊢
  have hindic_wt : ∀ s : Finset J, hammingNorm (indic s) = s.card := fun s ↦ by
    rw [hammingNorm]; congr 1; ext j; by_cases hj : j ∈ s <;> simp [indic, hj]
  have hT_mem : ∀ s ∈ T, indic s ∈ H₀ := fun s hs ↦ by
    rw [Submodule.mem_euclideanDual_span]; rintro _ rfl
    have hsum : y' ⬝ᵥ indic s = ((s ∩ B).card : ZMod 2) := by
      rw [show (s ∩ B).card = (Finset.univ.filter fun j : J ↦ j ∈ s ∩ B).card by
        congr 1; ext j; simp, Finset.card_filter, Nat.cast_sum, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjs : j ∈ s <;> by_cases hjB : j ∈ B
      · simp [indic, hjs, hjB, zmod2_ne_zero_iff.mp (Finset.mem_filter.mp hjB).2]
      · have hy0 : y' j = 0 :=
          not_not.mp fun h ↦ hjB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [indic, hjs, hjB, hy0]
      · simp [indic, hjs, hjB]
      · simp [indic, hjs, hjB]
    rw [hsum, ZMod.natCast_eq_zero_iff_even]; exact (hT_spec s hs).2
  let f : T → H₀ ⧸ E' := fun s ↦ Submodule.Quotient.mk ⟨indic s.1, hT_mem s.1 s.2⟩
  have hf_inj : Function.Injective f := fun s₁ s₂ heq ↦ by
    by_contra hne
    have hdiff_E : indic s₁.1 - indic s₂.1 ∈ E := (Submodule.Quotient.eq E').mp heq
    have hdiff_ne0 : indic s₁.1 - indic s₂.1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hne (Subtype.ext (hindic_inj h))
    have hwt5 := hdE.trans (Set.hammingMinDist_le_hammingNorm E.zero_mem hdiff_E hdiff_ne0)
    have hwt_le4 : hammingNorm (indic s₁.1 - indic s₂.1) ≤ 4 := by
      rw [show indic s₁.1 - indic s₂.1 = indic s₁.1 + indic s₂.1 from
        funext fun j ↦ CharTwo.sub_eq_add _ _]
      exact (hammingNorm_add_le _ _).trans (by
        rw [hindic_wt, hindic_wt]
        exact add_le_add (hT_spec s₁.1 s₁.2).1 (hT_spec s₂.1 s₂.2).1)
    omega
  have hle_card : T.card ≤ Nat.card (H₀ ⧸ E') := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hf_inj
  rw [hT_card, hcardQ] at hle_card
  have hnum : ¬ (1 + (20 - b) + (20 - b).choose 2 + b.choose 2 ≤ 128) := by
    interval_cases b <;> decide
  exact hnum hle_card

end ResidualAndDualVanishing

/-! ### 4. Step 4: Binary MacWilliams equation `21 * B_6 + 5 * B_7 + B_{10} = 120` -/

section MacWilliamsEquation

/-- Combining MacWilliams identities for weights `0, 2, 4` with dual symmetry and `B_1..B_5 = 0`
yields `21 * B_6(D^⊥) + 5 * B_7(D^⊥) + B_{10}(D^⊥) = 120`. -/
lemma macWilliams_linear_relation (D : LinearCode (ZMod 2) (Fin 21))
    (hdim : Module.finrank (ZMod 2) D = 12)
    (hd6 : 6 ≤ (D : Set (Fin 21 → ZMod 2)).hammingMinDist)
    (h1 : (1 : Fin 21 → ZMod 2) ∈ D.euclideanDual)
    (hB_zero : ∀ b, 1 ≤ b → b ≤ 5 →
      (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution b = 0) :
    21 * (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution 6 +
      5 * (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution 7 +
      (D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution 10 = 120 := by
  let B : ℕ → ℤ := fun j ↦ ((D.euclideanDual : Set (Fin 21 → ZMod 2)).weightDistribution j : ℤ)
  have hB_symm : ∀ j ≤ 21, B j = B (21 - j) := fun j hj ↦
    congrArg Nat.cast (weightDistribution_euclideanDual_symm h1 hj)
  have hB0 : B 0 = 1 := by simp [B, Set.weightDistribution_zero D.euclideanDual.zero_mem]
  have hB21 : B 21 = 1 := by rw [← hB_symm 0 (by decide), hB0]
  have hB_lo : ∀ j, 1 ≤ j → j ≤ 5 → B j = 0 := fun j h1 h5 ↦ by simp [B, hB_zero j h1 h5]
  have hB_hi : ∀ j, 16 ≤ j → j ≤ 20 → B j = 0 := fun j h16 h20 ↦ by
    rw [hB_symm j (by omega)]; exact hB_lo (21 - j) (by omega) (by omega)
  have hdim_dual : Module.finrank (ZMod 2) D.euclideanDual = 9 := by
    have h := Submodule.finrank_add_finrank_euclideanDual D; rw [hdim, Fintype.card_fin] at h; omega
  have hA_van : ∀ w : ℕ, 1 ≤ w → w ≤ 5 →
      (D : Set (Fin 21 → ZMod 2)).weightDistribution w = 0 := fun w hw1 hw5 ↦ by
    by_contra hne
    obtain ⟨x, hxD, hxwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hxwt; omega
    have h6 := hd6.trans (Set.hammingMinDist_le_hammingNorm D.zero_mem hxD hx0)
    omega
  have hmw0 := binary_macWilliams_identity D.euclideanDual 0
  have hmw2 := binary_macWilliams_identity D.euclideanDual 2
  have hmw4 := binary_macWilliams_identity D.euclideanDual 4
  rw [Submodule.euclideanDual_euclideanDual, hdim_dual, Fintype.card_fin] at hmw0 hmw2 hmw4
  rw [Set.weightDistribution_zero D.zero_mem] at hmw0
  rw [hA_van 2 (by decide) (by decide)] at hmw2
  rw [hA_van 4 (by decide) (by decide)] at hmw4
  have h0' : (405504 : ℤ) = ∑ j ∈ Finset.range 22, B j * (33 * (24 * krawtchouk 2 21 0 j)) := by
    calc (405504 : ℤ) = 33 * 24 * ((2 ^ 9 : ℤ) * (1 : ℕ)) := by norm_num
      _ = 33 * 24 * ∑ j ∈ Finset.range 22, B j * krawtchouk 2 21 0 j := by rw [hmw0]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2' : (0 : ℤ) = ∑ j ∈ Finset.range 22, B j * (7 * 12 * (2 * krawtchouk 2 21 2 j)) := by
    calc (0 : ℤ) = 7 * 12 * 2 * ((2 ^ 9 : ℤ) * (0 : ℕ)) := by norm_num
      _ = 7 * 12 * 2 * ∑ j ∈ Finset.range 22, B j * krawtchouk 2 21 2 j := by rw [hmw2]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h4' : (0 : ℤ) = ∑ j ∈ Finset.range 22, B j * (24 * krawtchouk 2 21 4 j) := by
    calc (0 : ℤ) = 24 * ((2 ^ 9 : ℤ) * (0 : ℕ)) := by norm_num
      _ = 24 * ∑ j ∈ Finset.range 22, B j * krawtchouk 2 21 4 j := by rw [hmw4]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcomb : (405504 : ℤ) =
      ∑ j ∈ Finset.range 22,
        B j * (33 * (24 * krawtchouk 2 21 0 j) + 7 * 12 * (2 * krawtchouk 2 21 2 j) +
          24 * krawtchouk 2 21 4 j) := by
    have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) h0' h2') h4'
    simp only [add_zero, ← Finset.sum_add_distrib] at hsum
    exact hsum.trans (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hpoly : ∀ j ∈ Finset.range 22,
      B j * (33 * (24 * krawtchouk 2 21 0 j) + 7 * 12 * (2 * krawtchouk 2 21 2 j) +
        24 * krawtchouk 2 21 4 j) =
      B j * ((((21 : ℤ) - 2 * j) ^ 2 - 9) * (((21 : ℤ) - 2 * j) ^ 2 - 25)) := fun j hj ↦ by
    have hjle : j ≤ 21 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk0 := krawtchouk_two_zero 21 j
    have hk2 := two_mul_krawtchouk_two_two hjle
    have hk4 := twentyFour_mul_krawtchouk_two_four hjle
    rw [hk0, hk2, hk4]; ring
  rw [Finset.sum_congr rfl hpoly] at hcomb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcomb
  rw [hB0, hB21, hB_lo 1 (by decide) (by decide), hB_lo 2 (by decide) (by decide),
    hB_lo 3 (by decide) (by decide), hB_lo 4 (by decide) (by decide),
    hB_lo 5 (by decide) (by decide), hB_hi 16 (by decide) (by decide),
    hB_hi 17 (by decide) (by decide), hB_hi 18 (by decide) (by decide),
    hB_hi 19 (by decide) (by decide), hB_hi 20 (by decide) (by decide),
    hB_symm 15 (by decide), hB_symm 14 (by decide), hB_symm 11 (by decide)] at hcomb
  norm_num at hcomb
  have hlin : 21 * B 6 + 5 * B 7 + B 10 = 120 := by linarith
  dsimp only [B] at hlin; exact_mod_cast hlin

end MacWilliamsEquation

end Papers.arxiv_2510_22259
