module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14568.LinearCAChar

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Topological Mixing of Expansive Linear GCAs on `(ℤ/pℤ)^n` and Example 1

Proves that every expansive GCA on `(ℤ/pℤ)^n` is topologically mixing (used in Theorem 6
`espimplicatrans` and Remark 2), and formalizes **Example 1** (`ex:1`, `main.tex:1124-1153`):
the injective 2D binary linear GCA `M = [[0, 1], [1, X]]` which is topologically mixing (hence
topologically transitive) yet not expansive.

## Main definitions

- `example1Matrix`, `example1GCA`: the `2 × 2` Laurent matrix and GCA over `(ℤ/2ℤ)^2` from
  Example 1 (`main.tex:1132`).

## Main results

- `isTopologicallyMixing_evalMatrix_of_det_pow_sub_one_ne_zero`: an injective linear GCA with
  `det (M^d - I) ≠ 0` for all `d > 0` is topologically mixing.
- `isTopologicallyMixing_of_isExpansive_zmod_pi`: every expansive GCA on `(ℤ/pℤ)^n` is
  topologically mixing.
- `exists_injective_transitive_not_expansive` (**Example 1**, `ex:1`, `main.tex:1124-1153`):
  `example1GCA` is injective, topologically mixing, topologically transitive, and not expansive.
-/

public section

namespace Papers.arxiv_2510_14568

open LaurentPolynomial Matrix

private theorem det_map_reflectPoly {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) :
    (A.map reflectPoly).det = reflectPoly A.det := by
  simp only [Matrix.det_apply, map_sum, Matrix.map_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]

private abbrev WindowVec (K : Type*) (R n : ℕ) := Fin (2 * R + 1) → Fin n → K

/-- For an injective linear GCA `evalMatrix M` on `(ℤ/pℤ)^n`, if `det (M^d - I) ≠ 0` for all
`d > 0`, then `evalMatrix M` is topologically mixing. -/
theorem isTopologicallyMixing_evalMatrix_of_det_pow_sub_one_ne_zero {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p))) (hu : IsUnit M.det)
    (hdet : ∀ d : ℕ, 0 < d → (M ^ d - 1).det ≠ 0) :
    (evalMatrix M).IsTopologicallyMixing := by
  classical
  let K := ZMod p
  rw [GCA.isTopologicallyMixing_iff_cylinders]
  intro R u v
  let Mstar : Matrix (Fin n) (Fin n) (LaurentPolynomial K) := (Mᵀ).map reflectPoly
  have hMstar_pow : ∀ m : ℕ, Mstar ^ m = ((M ^ m)ᵀ).map reflectPoly := by
    intro m
    induction m with
    | zero =>
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne hij]
    | succ m ih =>
      rw [pow_succ', pow_succ, Matrix.transpose_mul, ih]
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, Mstar]
  let res : (ℤ → Fin n → K) →ₗ[K] WindowVec K R n :=
    { toFun := fun c t i ↦ c ((t : ℤ) - (R : ℤ)) i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let applyMatLin : Matrix (Fin n) (Fin n) (LaurentPolynomial K) →
      (ℤ → Fin n → K) →ₗ[K] (ℤ → Fin n → K) := fun A ↦
    { toFun := applyMatrix A
      map_add' := applyMatrix_add_vec A
      map_smul' := fun a c ↦ by
        ext z i
        simp only [applyMatrix_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring }
  let Φ : ℕ → (ℤ → Fin n → K) →ₗ[K] (WindowVec K R n × WindowVec K R n) := fun m ↦
    LinearMap.prod res (res.comp (applyMatLin (M ^ m)))
  let toLP : WindowVec K R n → (Fin n → LaurentPolynomial K) := fun α i ↦
    ∑ t : Fin (2 * R + 1), C (α t i) * T ((t : ℤ) - (R : ℤ))
  have htoLP_inj : Function.Injective toLP := by
    intro α₁ α₂ heq
    ext t i
    have hcoeff := congrArg (fun f : LaurentPolynomial K ↦ f.coeff ((t : ℤ) - (R : ℤ)))
      (congrFun heq i)
    have heval : ∀ α : WindowVec K R n, (toLP α i).coeff ((t : ℤ) - (R : ℤ)) = α t i := fun α ↦ by
      dsimp only [toLP]
      rw [coeff_sum_laurent, Finset.sum_eq_single t]
      · simp [LaurentPolynomial.coeff_C_mul]
      · intro s _ hst
        rw [LaurentPolynomial.coeff_C_mul, coeff_T]
        have hne : (s : ℤ) - (R : ℤ) ≠ (t : ℤ) - (R : ℤ) := fun h ↦ hst (Fin.ext (by omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ t) h
    rwa [heval α₁, heval α₂] at hcoeff
  have hnot_surj_witness : ∀ m : ℕ, ¬ Function.Surjective (Φ m) →
      ∃ p_ab : WindowVec K R n × WindowVec K R n,
        p_ab ≠ 0 ∧ toLP p_ab.1 + (Mstar ^ m) *ᵥ toLP p_ab.2 = 0 := by
    intro m hns
    have hlt : LinearMap.range (Φ m) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      exact hns (LinearMap.range_eq_top.mp htop)
    obtain ⟨f, hf_ne, hf_zero⟩ : ∃ f : (WindowVec K R n × WindowVec K R n) →ₗ[K] K, f ≠ 0 ∧
        ∀ x ∈ LinearMap.range (Φ m), f x = 0 := by
      let Q := (WindowVec K R n × WindowVec K R n) ⧸ LinearMap.range (Φ m)
      have hQ_nt : Nontrivial Q := by
        have hnot : ∃ w : WindowVec K R n × WindowVec K R n, w ∉ LinearMap.range (Φ m) := by
          by_contra hall; push Not at hall
          exact hlt.ne (eq_top_iff.mpr fun w _ ↦ hall w)
        obtain ⟨w, hw⟩ := hnot
        refine ⟨⟨Submodule.mkQ _ w, 0, fun h ↦ hw ?_⟩⟩
        have hmem : w ∈ LinearMap.ker (Submodule.mkQ (LinearMap.range (Φ m))) := h
        rwa [Submodule.ker_mkQ] at hmem
      obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
      obtain ⟨_, ⟨bQ⟩⟩ := Module.Basis.exists_basis K Q
      have hex_idx : ∃ idx, bQ.repr q₀ idx ≠ 0 := by
        by_contra hall; push Not at hall
        exact hq₀ (bQ.repr.injective (by ext idx; simp [hall idx]))
      obtain ⟨idx, hidx⟩ := hex_idx
      let g : Q →ₗ[K] K := (Finsupp.lapply idx).comp bQ.repr.toLinearMap
      refine ⟨g.comp (Submodule.mkQ _), ?_, fun x hx ↦ ?_⟩
      · intro hf0
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
        have := congrArg (fun l : (WindowVec K R n × WindowVec K R n) →ₗ[K] K ↦ l w) hf0
        exact hidx this
      · have hmk : Submodule.mkQ (LinearMap.range (Φ m)) x = 0 := by
          change x ∈ LinearMap.ker (Submodule.mkQ (LinearMap.range (Φ m)))
          rwa [Submodule.ker_mkQ]
        simp only [LinearMap.comp_apply, hmk, map_zero]
    let e₁ : Fin (2 * R + 1) → Fin n → WindowVec K R n × WindowVec K R n := fun t i ↦
      (fun t' i' ↦ if t' = t ∧ i' = i then 1 else 0, 0)
    let e₂ : Fin (2 * R + 1) → Fin n → WindowVec K R n × WindowVec K R n := fun t i ↦
      (0, fun t' i' ↦ if t' = t ∧ i' = i then 1 else 0)
    let α : WindowVec K R n := fun t i ↦ f (e₁ t i)
    let β : WindowVec K R n := fun t i ↦ f (e₂ t i)
    have hf_repr : ∀ p : WindowVec K R n × WindowVec K R n,
        f p = (∑ t : Fin (2 * R + 1), ∑ i : Fin n, α t i * p.1 t i) +
              (∑ t : Fin (2 * R + 1), ∑ i : Fin n, β t i * p.2 t i) := by
      intro p
      have hp_eq : p =
          (∑ t : Fin (2 * R + 1), ∑ i : Fin n, p.1 t i • e₁ t i) +
          (∑ t : Fin (2 * R + 1), ∑ i : Fin n, p.2 t i • e₂ t i) := by
        refine Prod.ext (funext fun t ↦ funext fun i ↦ ?_) (funext fun t ↦ funext fun i ↦ ?_)
        · change p.1 t i =
            ((∑ s, ∑ j, p.1 s j • e₁ s j).1 + (∑ s, ∑ j, p.2 s j • e₂ s j).1) t i
          rw [Pi.add_apply]
          have h2 : (∑ s, ∑ j, p.2 s j • e₂ s j).1 = (0 : Fin (2 * R + 1) → Fin n → K) := by
            simp only [Prod.fst_sum, Prod.smul_fst, e₂, smul_zero, Finset.sum_const_zero]
          rw [h2, Pi.zero_apply, add_zero]
          have h1 : (∑ s, ∑ j, p.1 s j • e₁ s j).1 t i =
              ∑ s, ∑ j, p.1 s j * (if t = s ∧ i = j then (1 : K) else 0) := by
            simp only [Prod.fst_sum, Prod.smul_fst, e₁, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul]
          rw [h1, Finset.sum_eq_single t, Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
          · intro s _ hst
            exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hst]
          · intro h; exact absurd (Finset.mem_univ t) h
        · change p.2 t i =
            ((∑ s, ∑ j, p.1 s j • e₁ s j).2 + (∑ s, ∑ j, p.2 s j • e₂ s j).2) t i
          rw [Pi.add_apply]
          have h1 : (∑ s, ∑ j, p.1 s j • e₁ s j).2 = (0 : Fin (2 * R + 1) → Fin n → K) := by
            simp only [Prod.snd_sum, Prod.smul_snd, e₁, smul_zero, Finset.sum_const_zero]
          rw [h1, Pi.zero_apply, zero_add]
          have h2 : (∑ s, ∑ j, p.2 s j • e₂ s j).2 t i =
              ∑ s, ∑ j, p.2 s j * (if t = s ∧ i = j then (1 : K) else 0) := by
            simp only [Prod.snd_sum, Prod.smul_snd, e₂, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul]
          rw [h2, Finset.sum_eq_single t, Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
          · intro s _ hst
            exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hst]
          · intro h; exact absurd (Finset.mem_univ t) h
      conv_lhs => rw [hp_eq]
      simp only [map_add, map_sum, map_smul, smul_eq_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hne : (α, β) ≠ 0 := by
      intro h0
      apply hf_ne
      apply LinearMap.ext
      intro p
      rw [hf_repr p]
      have hα0 : α = 0 := congrArg Prod.fst h0
      have hβ0 : β = 0 := congrArg Prod.snd h0
      simp [hα0, hβ0]
    refine ⟨(α, β), hne, ?_⟩
    ext j z
    let δ : ℤ → Fin n → K := fun w r ↦ if w = z ∧ r = j then 1 else 0
    have hzero := hf_zero (Φ m δ) ⟨δ, rfl⟩
    rw [hf_repr] at hzero
    have hterm1 : (∑ t : Fin (2 * R + 1), ∑ i : Fin n, α t i * (Φ m δ).1 t i) =
        (toLP α j).coeff z := by
      dsimp only [toLP, Φ, res, δ]
      rw [coeff_sum_laurent]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [LaurentPolynomial.coeff_C_mul, coeff_T, Finset.sum_eq_single j]
      · by_cases htz : (t : ℤ) - (R : ℤ) = z <;> simp [htz]
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hterm2 : (∑ t : Fin (2 * R + 1), ∑ i : Fin n, β t i * (Φ m δ).2 t i) =
        (((Mstar ^ m) *ᵥ toLP β) j).coeff z := by
      have hΦ2 : ∀ t i, (Φ m δ).2 t i = ((M ^ m) i j).coeff (((t : ℤ) - (R : ℤ)) - z) := by
        intro t i
        change applyMatrix (M ^ m) δ ((t : ℤ) - (R : ℤ)) i = _
        rw [applyMatrix_eq]
        rw [Finset.sum_eq_single j]
        · let k₀ : ℤ := ((t : ℤ) - (R : ℤ)) - z
          by_cases hk₀ : k₀ ∈ ((M ^ m) i j).coeff.support
          · rw [Finset.sum_eq_single k₀]
            · have hsub : (t : ℤ) - (R : ℤ) - k₀ = z := by dsimp only [k₀]; omega
              simp [δ, hsub, k₀]
            · intro k _ hk
              have hne : (t : ℤ) - (R : ℤ) - k ≠ z := by dsimp only [k₀] at hk; omega
              simp [δ, hne]
            · intro h; exact absurd hk₀ h
          · have h0 : ((M ^ m) i j).coeff k₀ = 0 := by
              simpa [Finsupp.mem_support_iff] using hk₀
            rw [h0]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hne : (t : ℤ) - (R : ℤ) - k ≠ z := by
              intro hsub
              have heq : k = k₀ := by dsimp only [k₀]; omega
              subst heq; exact hk₀ hk
            simp [δ, hne]
        · intro r _ hrj
          refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [δ, hrj]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [hΦ2]
      rw [Finset.sum_comm, Matrix.mulVec, dotProduct, coeff_sum_laurent]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hMstar_pow m, Matrix.map_apply, Matrix.transpose_apply]
      dsimp only [toLP]
      rw [Finset.mul_sum, coeff_sum_laurent]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hmul : reflectPoly ((M ^ m) i j) * (C (β t i) * T ((t : ℤ) - (R : ℤ))) =
          C (β t i) * (T ((t : ℤ) - (R : ℤ)) * reflectPoly ((M ^ m) i j)) := by ring
      rw [hmul, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_T_mul, reflectPoly_coeff]
      have harg : -(z - ((t : ℤ) - (R : ℤ))) = (t : ℤ) - (R : ℤ) - z := by omega
      rw [harg]
    simp only [Pi.add_apply, Pi.zero_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [← hterm1, ← hterm2]
    exact hzero
  -- Pigeonhole on finite `W × W` forces `∃ N, ∀ m ≥ N, Surjective (Φ m)`.
  have hev_surj : ∃ N : ℕ, ∀ m ≥ N, Function.Surjective (Φ m) := by
    by_contra hno
    push Not at hno
    have hinf : ∀ k : ℕ, ∃ m ≥ k, ¬ Function.Surjective (Φ m) := fun k ↦ hno k
    let nextBad : ℕ → ℕ := fun k ↦ Nat.find (hinf (k + 1))
    let bad : ℕ → ℕ := fun t ↦ Nat.rec (Nat.find (hinf 0)) (fun _ prev ↦ nextBad prev) t
    have hbad_ns : ∀ t : ℕ, ¬ Function.Surjective (Φ (bad t)) := by
      intro t
      cases t with
      | zero => exact (Nat.find_spec (hinf 0)).2
      | succ t => exact (Nat.find_spec (hinf (bad t + 1))).2
    have hbad_lt : ∀ t : ℕ, bad t < bad (t + 1) := by
      intro t
      have hge := (Nat.find_spec (hinf (bad t + 1))).1
      change bad t < Nat.find (hinf (bad t + 1))
      omega
    have hbad_mono : StrictMono bad := strictMono_nat_of_lt_succ hbad_lt
    choose wit hwit_ne hwit_eq using fun t ↦ hnot_surj_witness (bad t) (hbad_ns t)
    obtain ⟨t₁, t₂, hne_t, heq_wit⟩ := Finite.exists_ne_map_eq_of_infinite wit
    wlog hlt_t : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ t₁ hne_t.symm heq_wit.symm (lt_of_le_of_ne (not_lt.mp hlt_t) hne_t.symm)
    let m₁ := bad t₁
    let m₂ := bad t₂
    have hm_lt : m₁ < m₂ := hbad_mono hlt_t
    let α := (wit t₁).1
    let β := (wit t₁).2
    have heq₁ : toLP α + (Mstar ^ m₁) *ᵥ toLP β = 0 := hwit_eq t₁
    have heq₂ : toLP α + (Mstar ^ m₂) *ᵥ toLP β = 0 := by
      have h := hwit_eq t₂
      rwa [← heq_wit] at h
    have hβ_ne : toLP β ≠ 0 := by
      intro hβ0
      rw [hβ0, Matrix.mulVec_zero, add_zero] at heq₁
      have htoLP0 : toLP 0 = 0 := funext fun i ↦ by
        dsimp only [toLP]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have h0 : ((0 : WindowVec K R n) t i) = 0 := rfl
        rw [h0, map_zero, zero_mul]
      have hα0 : α = 0 := htoLP_inj (heq₁.trans htoLP0.symm)
      have hβ0' : β = 0 := htoLP_inj (hβ0.trans htoLP0.symm)
      exact hwit_ne t₁ (Prod.ext hα0 hβ0')
    let d : ℕ := m₂ - m₁
    have hd_pos : 0 < d := by omega
    have hdiff : (Mstar ^ m₁) *ᵥ ((Mstar ^ d - 1) *ᵥ toLP β) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, ← pow_add, Nat.add_sub_cancel' (le_of_lt hm_lt),
        Matrix.mul_one, Matrix.sub_mulVec]
      have hsub := congrArg₂ (· - ·) heq₂ heq₁
      simpa using hsub
    have hu_star : IsUnit Mstar.det := by
      have h1 : Mstar.det = reflectPoly M.det := by
        dsimp only [Mstar]
        rw [det_map_reflectPoly, Matrix.det_transpose]
      rw [h1]
      exact hu.map reflectPoly.toRingHom
    have hu_pow : IsUnit (Mstar ^ m₁).det := by
      rw [Matrix.det_pow]; exact hu_star.pow m₁
    have hker : (Mstar ^ d - 1) *ᵥ toLP β = 0 := by
      have hmul := congrArg (fun x ↦ ((Mstar ^ m₁).adjugate) *ᵥ x) hdiff
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      funext i
      have hi := congrFun hmul i
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hu_pow.ne_zero
    have hadj := congrArg (fun x ↦ ((Mstar ^ d - 1).adjugate) *ᵥ x) hker
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    have hdet_star : (Mstar ^ d - 1).det = 0 := by
      obtain ⟨i, hi⟩ : ∃ i, toLP β i ≠ 0 := by
        by_contra hall; push Not at hall; exact hβ_ne (funext hall)
      have h0 := congrFun hadj i
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right hi
    have hdet_M : (M ^ d - 1).det = 0 := by
      apply reflectPoly.injective
      rw [map_zero, ← Matrix.det_transpose, ← det_map_reflectPoly]
      have hmap : ((M ^ d - 1)ᵀ).map reflectPoly = Mstar ^ d - 1 := by
        rw [hMstar_pow d]
        apply Matrix.ext; intro i j
        simp only [Matrix.map_apply, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_apply,
          map_sub]
        congr 1
        by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply_eq]
        · simp [Matrix.one_apply_ne hij]
      rw [hmap]
      exact hdet_star
    exact hdet d hd_pos hdet_M
  obtain ⟨N, hN⟩ := hev_surj
  refine ⟨N, fun m hm ↦ ?_⟩
  let uW : WindowVec K R n := fun t i ↦ (u ((t : ℤ) - (R : ℤ)) i).toAdd
  let vW : WindowVec K R n := fun t i ↦ (v ((t : ℤ) - (R : ℤ)) i).toAdd
  obtain ⟨cAdd, hcAdd⟩ := hN m hm (uW, vW)
  refine ⟨fun z i ↦ Multiplicative.ofAdd (cAdd z i), fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hbd := abs_le.mp hj
    let t : Fin (2 * R + 1) := ⟨(j + R).toNat, by omega⟩
    have ht : (t : ℤ) - (R : ℤ) = j := by dsimp only [t]; omega
    ext i
    have h1 := congrFun (congrFun (congrArg Prod.fst hcAdd) t) i
    change cAdd ((t : ℤ) - (R : ℤ)) i = (u ((t : ℤ) - (R : ℤ)) i).toAdd at h1
    rw [ht] at h1
    exact h1
  · have hbd := abs_le.mp hj
    let t : Fin (2 * R + 1) := ⟨(j + R).toNat, by omega⟩
    have ht : (t : ℤ) - (R : ℤ) = j := by dsimp only [t]; omega
    ext i
    have h1 := congrFun (congrFun (congrArg Prod.snd hcAdd) t) i
    change applyMatrix (M ^ m) cAdd ((t : ℤ) - (R : ℤ)) i =
      (v ((t : ℤ) - (R : ℤ)) i).toAdd at h1
    rw [ht] at h1
    rw [← GCA.pow_apply, ← evalMatrix_pow, evalMatrix_apply]
    simpa [toAdd_ofAdd] using h1

/-- Every expansive linear GCA `evalMatrix M` over `(ℤ/pℤ)^n` satisfies `det (M^d - I) ≠ 0`
for every `d > 0`. -/
theorem det_pow_sub_one_ne_zero_of_isExpansive_evalMatrix {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial (ZMod p)))
    (hexp : (evalMatrix M).IsExpansive) (d : ℕ) (hd : 0 < d) :
    (M ^ d - 1).det ≠ 0 := by
  intro hdet0
  have hinj : Function.Injective (evalMatrix M) := ((evalMatrix M).isExpansive_iff.mp hexp).1.1
  let M_LS : Matrix (Fin n) (Fin n) (LaurentSeries (ZMod p)) :=
    M.map LaurentPolynomial.toLaurentSeries
  have hdet_LS : (M_LS ^ d - 1).det = 0 := by
    have hmap : M_LS ^ d - 1 = (M ^ d - 1).map LaurentPolynomial.toLaurentSeries := by
      have hpow : ∀ k : ℕ, M_LS ^ k = (M ^ k).map LaurentPolynomial.toLaurentSeries := by
        intro k
        induction k with
        | zero =>
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.one_apply_eq]
          · simp [Matrix.one_apply_ne hij]
        | succ k ihk =>
          rw [pow_succ, pow_succ, ihk]
          ext i j
          simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, M_LS]
      rw [hpow d]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne hij]
    rw [hmap]
    have h := RingHom.map_det LaurentPolynomial.toLaurentSeries (M ^ d - 1)
    rw [hdet0, map_zero] at h
    exact h.symm
  obtain ⟨v, hv0, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_LS
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_ker
  let c : ℤ → Fin n → Multiplicative (ZMod p) := seriesToConfig v
  have hc_ne : c ≠ 1 := by
    intro h1
    apply hv0
    ext i z
    have hzi := congrArg Multiplicative.toAdd (congrFun (congrFun h1 z) i)
    rw [show c z i = Multiplicative.ofAdd ((v i).coeff z) from seriesToConfig_apply v z i,
      toAdd_ofAdd] at hzi
    exact hzi
  have hc_per : (evalMatrix M)^[d] c = c := by
    dsimp only [c]
    rw [evalMatrix_iterate_seriesToConfig, hv_ker]
  have hc_zpow_per : ∀ m : ℤ,
      (evalMatrix M).zpow hinj m c = (evalMatrix M)^[(m % (d : ℤ)).toNat] c := by
    intro m
    have hdiv : (d : ℤ) * (m / (d : ℤ)) + m % (d : ℤ) = m := Int.mul_ediv_add_emod m (d : ℤ)
    have hmod_nn : 0 ≤ m % (d : ℤ) :=
      Int.emod_nonneg m (show (d : ℤ) ≠ 0 by exact_mod_cast Nat.pos_iff_ne_zero.mp hd)
    have hfix_mul : ∀ q : ℤ, (evalMatrix M).zpow hinj ((d : ℤ) * q) c = c := by
      have hfix_nat : ∀ k : ℕ, (evalMatrix M).zpow hinj ((d : ℤ) * (k : ℤ)) c = c := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have harg : (d : ℤ) * ((k + 1 : ℕ) : ℤ) = (d : ℤ) + (d : ℤ) * (k : ℤ) := by
            push_cast; ring
          rw [harg, GCA.zpow_add, ih, GCA.zpow_natCast, GCA.pow_apply, hc_per]
      intro q
      cases q with
      | ofNat k => exact hfix_nat k
      | negSucc k =>
        apply (evalMatrix M).zpow_injective hinj ((d : ℤ) * ((k + 1 : ℕ) : ℤ))
        rw [← GCA.zpow_add]
        have hsum : (d : ℤ) * ((k + 1 : ℕ) : ℤ) + (d : ℤ) * Int.negSucc k = 0 := by
          change (d : ℤ) * ((k + 1 : ℕ) : ℤ) + (d : ℤ) * -((k + 1 : ℕ) : ℤ) = 0
          ring
        rw [hsum, GCA.zpow_zero, GCA.id_apply, hfix_nat (k + 1)]
    have hrem_eq : m = m % (d : ℤ) + (d : ℤ) * (m / (d : ℤ)) := by omega
    conv_lhs =>
      rw [hrem_eq, GCA.zpow_add, hfix_mul,
        show m % (d : ℤ) = (((m % (d : ℤ)).toNat : ℕ) : ℤ) by omega,
        GCA.zpow_natCast, GCA.pow_apply]
  have hB_each : ∀ r : Fin d, ∃ B : ℤ, ∀ j : ℤ, j < B → (evalMatrix M)^[r.1] c j = 1 := fun r ↦
    isLeftZero_iff.mp ((evalMatrix M).isLeftZero_iterate r.1 (isLeftZero_seriesToConfig v))
  choose Br hBr using hB_each
  let B : ℤ := Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ Br
  obtain ⟨W, hW⟩ := ((evalMatrix M).isExpansive_iff_exists_window_zpow hinj).mp hexp
  let c' : ℤ → Fin n → Multiplicative (ZMod p) := shiftZ (B - (W : ℤ) - 1) c
  have hc'_eq1 : c' = 1 := hW c' fun m j hj ↦ by
    dsimp only [c']
    rw [((evalMatrix M).zpow hinj m).map_shiftZ, shiftZ_apply, hc_zpow_per m]
    have hrem_lt : (m % (d : ℤ)).toNat < d := by
      have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < d by exact_mod_cast hd)
      have h2 := Int.emod_nonneg m (show (d : ℤ) ≠ 0 by exact_mod_cast Nat.pos_iff_ne_zero.mp hd)
      omega
    have hbd := abs_le.mp hj
    exact hBr ⟨(m % (d : ℤ)).toNat, hrem_lt⟩ (j + (B - (W : ℤ) - 1))
      (lt_of_lt_of_le (by omega) (Finset.inf'_le Br (Finset.mem_univ _)))
  apply hc_ne
  ext z i
  have h1 := congrFun hc'_eq1 (z - (B - (W : ℤ) - 1))
  have h2 : c z = 1 := by simpa [c', shiftZ_apply] using h1
  exact congrArg Multiplicative.toAdd (congrFun h2 i)

/-- Every expansive GCA on `(ℤ/pℤ)^n` is topologically mixing (and hence topologically
transitive). -/
theorem isTopologicallyMixing_of_isExpansive_zmod_pi {p : ℕ} [Fact p.Prime] {n : ℕ}
    (F : GCA (Fin n → Multiplicative (ZMod p))) (hexp : F.IsExpansive) :
    F.IsTopologicallyMixing := by
  obtain ⟨M, rfl⟩ := F.exists_matrix
  have hu : IsUnit M.det :=
    (injective_evalMatrix_iff M).mp ((evalMatrix M).isExpansive_iff.mp hexp).1.1
  exact isTopologicallyMixing_evalMatrix_of_det_pow_sub_one_ne_zero M hu
    (det_pow_sub_one_ne_zero_of_isExpansive_evalMatrix M hexp)

/-! ### Example 1 (`ex:1`, `main.tex:1124-1153`) -/

/-- The `2 × 2` matrix `M = [[0, 1], [1, X]]` over `ℤ/2ℤ` from Example 1 (`main.tex:1132`). -/
noncomputable def example1Matrix :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial (ZMod 2)) :=
  !![0, 1; 1, T 1]

/-- The GCA `F` on `(ℤ/2ℤ)^2` from Example 1 (`main.tex:1124-1153`). -/
noncomputable def example1GCA : GCA (Fin 2 → Multiplicative (ZMod 2)) :=
  evalMatrix example1Matrix

private theorem char2_add_self (x : LaurentPolynomial (ZMod 2)) : x + x = 0 := by
  ext z
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]
  generalize x.coeff z = a
  fin_cases a <;> decide

private theorem char2_neg_eq (x : LaurentPolynomial (ZMod 2)) : -x = x :=
  (eq_neg_of_add_eq_zero_left (char2_add_self x)).symm

theorem example1Matrix_det : example1Matrix.det = 1 := by
  rw [example1Matrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, one_mul, zero_sub, char2_neg_eq]

theorem example1GCA_injective : Function.Injective example1GCA := by
  rw [example1GCA, injective_evalMatrix_iff, example1Matrix_det]
  exact isUnit_one

/-- Fibonacci polynomial recurrence over `ZMod 2`: `a_0 = 0`, `a_1 = 1`,
`a_{k+2} = X * a_{k+1} + a_k`. -/
private noncomputable def fibPoly : ℕ → LaurentPolynomial (ZMod 2)
  | 0 => 0
  | 1 => 1
  | k + 2 => T 1 * fibPoly (k + 1) + fibPoly k

private theorem example1Matrix_pow (d : ℕ) (hd : 1 ≤ d) :
    example1Matrix ^ d = !![fibPoly (d - 1), fibPoly d; fibPoly d, fibPoly (d + 1)] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example1Matrix, fibPoly]
  | succ k ih =>
    have hsub : k + 1 + 1 - 1 = k + 1 := by omega
    rw [pow_succ, ih (by omega), example1Matrix]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
    · change fibPoly (k + 1 - 1) * 0 + fibPoly (k + 1) * 1 = fibPoly (k + 1 + 1 - 1)
      simp [hsub]
    · change fibPoly (k + 1 - 1) * 1 + fibPoly (k + 1) * T 1 = fibPoly (k + 1 + 1)
      rw [mul_one, mul_comm, add_comm]
      rfl
    · change fibPoly (k + 1) * 0 + fibPoly (k + 1 + 1) * 1 = fibPoly (k + 1 + 1)
      simp
    · change fibPoly (k + 1) * 1 + fibPoly (k + 1 + 1) * T 1 = fibPoly (k + 1 + 1 + 1)
      rw [mul_one, mul_comm, add_comm]
      rfl

private theorem fibPoly_coeff_lead (d : ℕ) (hd : 1 ≤ d) :
    (fibPoly d).coeff ((d : ℤ) - 1) = 1 ∧
    ∀ z : ℤ, (d : ℤ) - 1 < z → (fibPoly d).coeff z = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => omega
    | 1 =>
      simp only [fibPoly, Nat.cast_one, sub_self, LaurentPolynomial.coeff_one, ↓reduceIte,
        true_and]
      intro z hz
      simp [ne_of_gt hz]
    | 2 =>
      have h2 : fibPoly 2 = T 1 := by simp [fibPoly]
      rw [h2]
      constructor
      · rw [coeff_T]; simp
      · intro z hz
        rw [coeff_T]; simp [show (1 : ℤ) ≠ z by omega]
    | k + 3 =>
      have ih1 := ih (k + 2) (by omega) (by omega)
      have ih2 := ih (k + 1) (by omega) (by omega)
      rw [fibPoly]
      constructor
      · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_T_mul]
        have h1 : (((k + 3 : ℕ) : ℤ) - 1) - 1 = ((k + 2 : ℕ) : ℤ) - 1 := by push_cast; omega
        rw [h1, ih1.1, ih2.2 _ (by push_cast; omega), add_zero]
      · intro z hz
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_T_mul,
          ih1.2 (z - 1) (by push_cast at hz ⊢; omega),
          ih2.2 z (by push_cast at hz ⊢; omega), add_zero]

theorem example1GCA_isTopologicallyMixing : example1GCA.IsTopologicallyMixing := by
  apply isTopologicallyMixing_evalMatrix_of_det_pow_sub_one_ne_zero example1Matrix
    (by rw [example1Matrix_det]; exact isUnit_one)
  intro d hd
  have hdet1 : (example1Matrix ^ d).det = 1 := by
    rw [Matrix.det_pow, example1Matrix_det, one_pow]
  rw [example1Matrix_pow d hd] at hdet1 ⊢
  rw [Matrix.det_fin_two] at hdet1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hdet1
  have hdet_sub :
      (!![fibPoly (d - 1), fibPoly d; fibPoly d, fibPoly (d + 1)] - 1).det =
      fibPoly (d - 1) + fibPoly (d + 1) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
    have hcalc :
        (fibPoly (d - 1) - 1) * (fibPoly (d + 1) - 1) - fibPoly d * fibPoly d =
        (fibPoly (d - 1) * fibPoly (d + 1) - fibPoly d * fibPoly d) +
          (-(fibPoly (d - 1) + fibPoly (d + 1))) + 1 := by ring
    rw [hcalc, hdet1, char2_neg_eq, add_assoc, add_comm (fibPoly (d - 1) + fibPoly (d + 1)),
      ← add_assoc, char2_add_self 1, zero_add]
  rw [hdet_sub]
  intro h0
  have hcoeff := congrArg (fun f : LaurentPolynomial (ZMod 2) ↦ f.coeff (d : ℤ)) h0
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hcoeff
  have hlead := (fibPoly_coeff_lead (d + 1) (by omega)).1
  have harg : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by push_cast; omega
  rw [harg] at hlead
  have hprev : (fibPoly (d - 1)).coeff (d : ℤ) = 0 := by
    by_cases hd1 : d = 1
    · subst hd1; simp [fibPoly]
    · exact (fibPoly_coeff_lead (d - 1) (by omega)).2 (d : ℤ) (by omega)
  rw [hprev, hlead, zero_add] at hcoeff
  exact one_ne_zero hcoeff

theorem example1GCA_isTopologicallyTransitive : example1GCA.IsTopologicallyTransitive :=
  example1GCA_isTopologicallyMixing.isTopologicallyTransitive

theorem example1GCA_not_isExpansive : ¬ example1GCA.IsExpansive := by
  intro hexp
  have hR := ((example1GCA.isExpansive_iff_front example1GCA_injective 0).mp hexp).2
  let c₀ : ℤ → Fin 2 → Multiplicative (ZMod 2) := fun z i ↦
    if z = 0 ∧ i = 0 then Multiplicative.ofAdd 1 else 1
  have hc₀ : c₀ ∈ RightFront (Fin 2 → Multiplicative (ZMod 2)) 0 := by
    rw [mem_rightFront_iff]
    refine ⟨fun h1 ↦ ?_, fun z hz ↦ ?_⟩
    · have := congrArg Multiplicative.toAdd (congrFun h1 0)
      simp [c₀] at this
    · ext i; simp [c₀, ne_of_lt hz]
  let Minv : Matrix (Fin 2) (Fin 2) (LaurentPolynomial (ZMod 2)) := !![T 1, 1; 1, 0]
  have hMinv : example1Matrix * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example1Matrix, Minv, Matrix.mul_apply, Fin.sum_univ_two, char2_add_self]
  have hinv_eq : example1GCA.invOfInjective example1GCA_injective = evalMatrix Minv := by
    ext c z i
    have h1 : example1GCA (example1GCA.invOfInjective example1GCA_injective c) =
        example1GCA (evalMatrix Minv c) := by
      rw [GCA.apply_invOfInjective, example1GCA, ← GCA.comp_apply, ← evalMatrix_mul, hMinv,
        evalMatrix_one, GCA.id_apply]
    exact congrArg Multiplicative.toAdd (congrFun (congrFun (example1GCA_injective h1) z) i)
  have hnonneg_mat : ∀ A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial (ZMod 2)),
      (∀ i j, ∀ k : ℤ, k < 0 → (A i j).coeff k = 0) →
      ∀ c : ℤ → Fin 2 → Multiplicative (ZMod 2),
        (∀ z : ℤ, z < 0 → c z = 1) → ∀ z : ℤ, z < 0 → evalMatrix A c z = 1 := by
    intro A hA c hc z hz
    ext i
    rw [evalMatrix_apply, toAdd_ofAdd, Pi.one_apply, toAdd_one, applyMatrix_eq]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : 0 ≤ k := by
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hk (hA i j k (not_le.mp hlt))
    have hc0 : (c (z - k) j).toAdd = 0 := by
      rw [hc (z - k) (by omega)]; rfl
    rw [hc0, mul_zero]
  have hM_nn : ∀ i j, ∀ k : ℤ, k < 0 → (example1Matrix i j).coeff k = 0 := by
    intro i j k hk
    fin_cases i <;> fin_cases j
    · simp [example1Matrix]
    · simp [example1Matrix, LaurentPolynomial.coeff_one, ne_of_lt hk]
    · simp [example1Matrix, LaurentPolynomial.coeff_one, ne_of_lt hk]
    · change (T (1 : ℤ) : LaurentPolynomial (ZMod 2)).coeff k = 0
      rw [coeff_T]; simp [show (1 : ℤ) ≠ k by omega]
  have hMinv_nn : ∀ i j, ∀ k : ℤ, k < 0 → (Minv i j).coeff k = 0 := by
    intro i j k hk
    fin_cases i <;> fin_cases j
    · change (T (1 : ℤ) : LaurentPolynomial (ZMod 2)).coeff k = 0
      rw [coeff_T]; simp [show (1 : ℤ) ≠ k by omega]
    · simp [Minv, LaurentPolynomial.coeff_one, ne_of_lt hk]
    · simp [Minv, LaurentPolynomial.coeff_one, ne_of_lt hk]
    · simp [Minv]
  have hstay : ∀ m : ℤ, ∀ z : ℤ, z < 0 →
      example1GCA.zpow example1GCA_injective m c₀ z = 1 := by
    intro m
    cases m with
    | ofNat k =>
      change ∀ z : ℤ, z < 0 → example1GCA.zpow example1GCA_injective (k : ℤ) c₀ z = 1
      rw [GCA.zpow_natCast]
      induction k with
      | zero => simpa using (mem_rightFront_iff.mp hc₀).2
      | succ k ih =>
        intro z hz
        rw [GCA.pow_apply, Function.iterate_succ_apply', ← GCA.pow_apply]
        exact hnonneg_mat example1Matrix hM_nn _ ih z hz
    | negSucc k =>
      rw [GCA.zpow_negSucc, hinv_eq]
      induction (k + 1) with
      | zero => simpa using (mem_rightFront_iff.mp hc₀).2
      | succ m ih =>
        intro z hz
        rw [GCA.pow_apply, Function.iterate_succ_apply', ← GCA.pow_apply]
        exact hnonneg_mat Minv hMinv_nn _ ih z hz
  obtain ⟨m, hm⟩ := hR c₀ hc₀
  have hlc_m : IsLeftZero (example1GCA.zpow example1GCA_injective m c₀) :=
    isLeftZero_iff.mpr ⟨0, hstay m⟩
  rw [rightPos_lt_iff_of_isLeftZero hlc_m 0] at hm
  obtain ⟨z, hz0, hzne⟩ := hm
  exact hzne (hstay m z hz0)

/-- **Example 1** (`main.tex:1124-1153`, `ex:1`): there exists an injective, topologically mixing
(hence topologically transitive) GCA on `(ℤ/2ℤ)^2` that is not expansive, showing that the converse
of Theorem 6 (`espimplicatrans`) fails in general. -/
theorem exists_injective_transitive_not_expansive :
    ∃ F : GCA (Fin 2 → Multiplicative (ZMod 2)),
      Function.Injective F ∧ F.IsTopologicallyMixing ∧ F.IsTopologicallyTransitive ∧
        ¬ F.IsExpansive :=
  ⟨example1GCA, example1GCA_injective, example1GCA_isTopologicallyMixing,
    example1GCA_isTopologicallyTransitive, example1GCA_not_isExpansive⟩

end Papers.arxiv_2510_14568
