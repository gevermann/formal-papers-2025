module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.ControlledCliffordT
public import Papers.arxiv_2512_24982.Optimality
public import Papers.arxiv_2512_24982.SelingerToffoli
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications, Discussion Obstruction, and Non-Vacuity Witnesses (Sections 5–6)

This module formalizes the applications and discussion results of `arXiv:2512.24982`:
- **Section 5.1 (`sec:catalysis`)**: universal constant-depth catalysis of arbitrary-angle
  `R_Z(α)` rotations (`catalysis_precision_bound`, `exists_primitive_poly_zmod2`, `catalystVec`,
  `catalystVec_norm_sq`, `catalystVec_is_eigenvector`, `catalysis_phase_kickback`).
- **Section 5.2 (Swap / Permutation test)**: qubit-permutation realization via `permGL σ` and
  Toffoli-depth-1 controlled permutations (`cnotUnitary_permGL_apply`,
  `controlled_permutation_depth_one`).
- **Section 6 footnote**: exact order-`2^k` obstruction for `GL_n(𝔽₂)` (`n ≥ 2^k / 2`) and
  `Sp(2n, 𝔽₂)` (`n ≥ 2^k / 4`) (`gl_zmod2_order_pow_two_bound`, `symplectic_order_pow_two_bound`).
- **Intended-domain joint non-vacuity witnesses** on nontrivial 3-qubit and 4-qubit circuits.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset Polynomial

/-! ### Section 5.1 (`sec:catalysis`): Catalyzing arbitrary-angle rotations -/

/-- **Section 5.1 precision bound (`main.tex:430`)**: for any `0 < ε`, choosing
`n = max 3 ⌈log₂(8 / ε)⌉₊` gives `n ≥ 3` and `2π / (2^n - 1) < ε`. -/
theorem catalysis_precision_bound {ε : ℝ} (hε0 : 0 < ε) :
    let n := max 3 ⌈Real.logb 2 (8 / ε)⌉₊
    3 ≤ n ∧ 2 * Real.pi / ((2 : ℝ) ^ n - 1) < ε := by
  intro n
  have hn3 : 3 ≤ n := le_max_left 3 _
  refine ⟨hn3, ?_⟩
  have h2n_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn3
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hlog_le : Real.logb 2 (8 / ε) ≤ (n : ℝ) := by
    calc Real.logb 2 (8 / ε) ≤ (⌈Real.logb 2 (8 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right 3 _)
  have h8div_le : 8 / ε ≤ (2 : ℝ) ^ n := by
    have h8pos : (0 : ℝ) < 8 / ε := by positivity
    calc 8 / ε = (2 : ℝ) ^ (Real.logb 2 (8 / ε)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) h8pos).symm
      _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
      _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hstep1 : 2 * Real.pi / ((2 : ℝ) ^ n - 1) < 8 / (2 : ℝ) ^ n := by
    rw [div_lt_div_iff₀ hpos h2n_pos]
    nlinarith
  have hstep2 : 8 / (2 : ℝ) ^ n ≤ ε := by
    rw [div_le_iff₀ h2n_pos]
    have := (div_le_iff₀ hε0).mp h8div_le
    linarith
  linarith

/-- **Section 5.1 primitive polynomial existence (`main.tex:430`)**: for every `n ≥ 1`, there exists
a monic irreducible polynomial `f ∈ 𝔽₂[X]` of degree `n` with `f(0) = 1` whose companion matrix
`C_f ∈ GL_n(𝔽₂)` has exact order `2^n - 1` and acts freely and transitively on `𝔽₂^n \ {0}`
(in particular, the `2^n - 1` orbit vectors `C_f^j e₀` are pairwise distinct). -/
theorem exists_primitive_poly_zmod2 {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : (ZMod 2)[X]) (hf0 : f.coeff 0 = 1),
      f.Monic ∧
      Irreducible f ∧
      f.natDegree = n ∧
      let Cf := companionGL n f hn hf0
      orderOf Cf = 2 ^ n - 1 ∧
      Function.Injective (fun j : Fin (2 ^ n - 1) ↦
        (Cf ^ j.1).val *ᵥ Pi.single ⟨0, hn⟩ (1 : ZMod 2)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 n
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n (by omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let α : K := g.1
  have hord_g : orderOf g = 2 ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  let f : (ZMod 2)[X] := minpoly (ZMod 2) α
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  have hf_monic : f.Monic := minpoly.monic hint
  have hf_irred : Irreducible f := minpoly.irreducible hint
  -- Show `f.natDegree = n` via counting powers of `α` in `K`.
  let d : ℕ := f.natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hint
  let φ : (Fin d → ZMod 2) →ₗ[ZMod 2] K :=
    { toFun := fun c ↦ ∑ i : Fin d, (c i : ZMod 2) • α ^ i.1
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let p : (ZMod 2)[X] := ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.1
    have hp_eval : Polynomial.aeval α p = 0 := by
      simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      simpa [φ, Algebra.smul_def] using hc
    have hdvd : f ∣ p := minpoly.dvd (ZMod 2) α hp_eval
    have hp0 : p = 0 := by
      by_contra hpne
      have hdeg_lt : p.natDegree < d := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun i _ ↦ ?_⟩
        dsimp only [Function.comp_apply]
        by_cases hci : c i = 0
        · simp [hci]; omega
        · rw [Polynomial.natDegree_C_mul_X_pow i.1 (c i) hci]; exact i.2
      have hle := Polynomial.natDegree_le_of_dvd hdvd hpne
      omega
    funext i
    have hcoeff := congrArg (fun q : (ZMod 2)[X] ↦ q.coeff i.1) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hj; simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hφ_surj : Function.Surjective φ := by
    intro x
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [φ, hx0]⟩
    · obtain ⟨m, hm⟩ := hg (Units.mk0 x hx0)
      have h2n_ge2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      have hxm : x = α ^ (m % (orderOf g : ℤ)).toNat := by
        have hpow : g ^ (m % (orderOf g : ℤ)).toNat = g ^ m := by
          have hord_ne : (orderOf g : ℤ) ≠ 0 := by rw [hord_g]; omega
          have hnn : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m hord_ne
          have h1 : g ^ (m % (orderOf g : ℤ)) = g ^ m := by
            rw [zpow_mod_orderOf]
          rw [← h1, ← zpow_natCast, Int.toNat_of_nonneg hnn]
        have hval := congrArg Units.val (hpow.trans hm)
        simpa [α] using hval.symm
      -- Divide `X ^ k` by `f` to write `α ^ k` as a `ZMod 2`-combination of `1, α, ..., α^{d-1}`.
      let k := (m % (orderOf g : ℤ)).toNat
      let r : (ZMod 2)[X] := (Polynomial.X ^ k) %ₘ f
      have hf_ne_one : f ≠ 1 := fun h1 ↦ hf_irred.not_isUnit (h1 ▸ isUnit_one)
      have hr_deg : r.natDegree < d :=
        Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) hf_monic hf_ne_one
      have hr_eval : Polynomial.aeval α r = x := by
        rw [hxm]
        have hf_aeval : Polynomial.aeval α f = 0 := minpoly.aeval (ZMod 2) α
        have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ k) f
        have hev := congrArg (Polynomial.aeval α) hdiv
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, hf_aeval, zero_mul,
          add_zero] at hev
        exact hev
      refine ⟨fun i ↦ r.coeff i.1, ?_⟩
      rw [← hr_eval]
      have hr_sum : r = ∑ i : Fin d, Polynomial.C (r.coeff i.1) * Polynomial.X ^ i.1 := by
        ext j
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        by_cases hj : j < d
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro i _ hi; simp [show j ≠ i.1 from fun h ↦ hi (Fin.ext h.symm)]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · rw [Finset.sum_eq_zero fun i _ ↦ by simp [show j ≠ i.1 from by omega]]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le hr_deg (Nat.le_of_not_lt hj))
      conv_rhs => rw [hr_sum]
      simp [φ, Algebra.smul_def]
  have hd_eq : d = n := by
    have hbij : Function.Bijective φ := ⟨hφ_inj, hφ_surj⟩
    have hcard_eq : Fintype.card (Fin d → ZMod 2) = Fintype.card K :=
      Fintype.card_of_bijective hbij
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, hcard] at hcard_eq
    exact Nat.pow_right_injective (by norm_num) hcard_eq
  have hf0 : f.coeff 0 = 1 := by
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
      fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hz2 (f.coeff 0) with h0 | h1
    · exfalso
      obtain ⟨q, hfq⟩ := Polynomial.X_dvd_iff.mpr h0
      rcases hf_irred.isUnit_or_isUnit hfq with hXu | hqu
      · exact Polynomial.not_isUnit_X hXu
      · have hαq : α * Polynomial.aeval α q = 0 := by
          have h := minpoly.aeval (ZMod 2) α
          simpa [f, hfq] using h
        have hqne : Polynomial.aeval α q ≠ 0 := (hqu.map (Polynomial.aeval α)).ne_zero
        exact g.ne_zero ((mul_eq_zero.mp hαq).resolve_right hqne)
    · exact h1
  -- Transport `φ` to `Fin n → ZMod 2` using `hd_eq : d = n` and prove `ψ (C_f *ᵥ v) = α * ψ v`!
  let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] K :=
    { toFun := fun c ↦ ∑ i : Fin n, (c i : ZMod 2) • α ^ i.1
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hψ_inj : Function.Injective ψ := by
    intro u v huv
    have hsum : ∀ w : Fin n → ZMod 2, φ (w ∘ finCongr hd_eq) = ψ w := fun w ↦
      Fintype.sum_equiv (finCongr hd_eq) _ _ fun i ↦ by simp
    have h1 : φ (u ∘ finCongr hd_eq) = φ (v ∘ finCongr hd_eq) := by rw [hsum, hsum, huv]
    have h2 := hφ_inj h1
    funext i
    simpa using congrFun h2 ((finCongr hd_eq).symm i)
  let Cf : GL (Fin n) (ZMod 2) := companionGL n f hn hf0
  have hψ_comp : ∀ v : Fin n → ZMod 2, ψ (Cf.val *ᵥ v) = α * ψ v := by
    have hαn : α ^ n = ∑ i : Fin n, (-(f.coeff i.1)) • α ^ i.1 := by
      have hev : Polynomial.aeval α f = 0 := minpoly.aeval (ZMod 2) α
      have hfs : f = Polynomial.X ^ n +
          ∑ i : Fin n, Polynomial.C (f.coeff i.1) * Polynomial.X ^ i.1 := by
        ext j
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul_X_pow]
        by_cases hjn : j = n
        · subst hjn
          rw [ite_eq_left rfl, Finset.sum_eq_zero (fun i _ ↦ by simp [Nat.ne_of_gt i.2]),
            add_zero, ← hd_eq]
          exact hf_monic.leadingCoeff
        · rw [ite_eq_right hjn, zero_add]
          by_cases hjlt : j < n
          · rw [Finset.sum_eq_single ⟨j, hjlt⟩]
            · simp
            · intro i _ hi; simp [show j ≠ i.1 from fun h ↦ hi (Fin.ext h.symm)]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [Finset.sum_eq_zero (fun i _ ↦ by simp [show j ≠ i.1 from by omega])]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hfs, map_add, map_pow, Polynomial.aeval_X, map_sum] at hev
      have hneg : α ^ n = -(∑ i : Fin n, (f.coeff i.1) • α ^ i.1) := by
        refine eq_neg_of_add_eq_zero_left ?_
        simpa [Algebra.smul_def] using hev
      rw [hneg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ (neg_smul (f.coeff i.1) (α ^ i.1)).symm
    intro v
    have hCf_val : Cf.val = companionMatrix n f := companionGL_val n f hn hf0
    rw [hCf_val]
    have hbasis : ∀ j : Fin n,
        ψ (companionMatrix n f *ᵥ Pi.single j (1 : ZMod 2)) = α * α ^ j.1 := by
      intro j
      by_cases hlast : j.1 + 1 < n
      · have hmul : companionMatrix n f *ᵥ Pi.single j (1 : ZMod 2) =
            Pi.single ⟨j.1 + 1, hlast⟩ (1 : ZMod 2) := by
          funext i
          simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply,
            companionMatrix_apply, ite_eq_left hlast]
          by_cases hi : i = ⟨j.1 + 1, hlast⟩
          · subst hi; simp
          · have : i.1 ≠ j.1 + 1 := fun h ↦ hi (Fin.ext h)
            simp [hi, this]
        rw [hmul]
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single ⟨j.1 + 1, hlast⟩]
        · simp [pow_succ']
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hmul : companionMatrix n f *ᵥ Pi.single j (1 : ZMod 2) = fun i ↦ -(f.coeff i.1) := by
          funext i
          simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply,
            companionMatrix_apply, ite_eq_right hlast]
        rw [hmul]
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, ← hαn, ← pow_succ']
        congr 1; omega
    have hv_sum : v = ∑ j : Fin n, v j • Pi.single j (1 : ZMod 2) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_sum]
    rw [Matrix.mulVec_sum, map_sum]
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm : companionMatrix n f *ᵥ (v j • Pi.single j (1 : ZMod 2)) =
        v j • (companionMatrix n f *ᵥ Pi.single j (1 : ZMod 2)) := Matrix.mulVec_smul _ _ _
    rw [hsm]
    have h1 := map_smul ψ (v j) (companionMatrix n f *ᵥ Pi.single j (1 : ZMod 2))
    have h2 : ∑ i : Fin n, (v j • companionMatrix n f *ᵥ Pi.single j (1 : ZMod 2)) i • α ^ i.1 =
        v j • ψ (companionMatrix n f *ᵥ Pi.single j (1 : ZMod 2)) := h1
    rw [h2, hbasis j, Algebra.smul_def, Algebra.smul_def]; ring
  have hψ_pow : ∀ (k : ℕ) (v : Fin n → ZMod 2), ψ ((Cf ^ k).val *ᵥ v) = α ^ k * ψ v := by
    intro k; induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, hψ_comp, ih, pow_succ', mul_assoc]
  have hψ_e0 : ψ (Pi.single ⟨0, hn⟩ (1 : ZMod 2)) = 1 := by
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨f, hf0, hf_monic, hf_irred, hd_eq, ?_, ?_⟩
  · -- `orderOf Cf = 2^n - 1` (since `Cf^k = 1 ↔ g^k = 1`).
    have hpow_iff : ∀ k : ℕ, Cf ^ k = 1 ↔ g ^ k = 1 := fun k ↦ by
      constructor
      · intro hk
        apply Units.ext
        have h1 := hψ_pow k (Pi.single ⟨0, hn⟩ (1 : ZMod 2))
        rw [hk, Units.val_one, Matrix.one_mulVec, hψ_e0, mul_one] at h1
        simpa [α] using h1.symm
      · intro hk
        apply Units.ext; apply Matrix.ext_of_mulVec_single
        intro j
        apply hψ_inj
        rw [hψ_pow k, Units.val_one, Matrix.one_mulVec]
        have hαk : α ^ k = 1 := by simpa [α] using congrArg Units.val hk
        rw [hαk, one_mul]
    have hord_eq : orderOf Cf = orderOf g :=
      orderOf_eq_orderOf_iff.mpr hpow_iff
    exact hord_eq.trans hord_g
  · -- Injectivity of `j ↦ Cf^j *ᵥ e₀` on `Fin (2^n - 1)`.
    intro j₁ j₂ heq
    have h1 := congrArg ψ heq
    rw [hψ_pow j₁.1, hψ_pow j₂.1, hψ_e0, mul_one, mul_one] at h1
    have hg_eq : g ^ j₁.1 = g ^ j₂.1 := Units.ext (by simpa [α] using h1)
    have hlt1 : j₁.1 < orderOf g := hord_g.symm ▸ j₁.2
    have hlt2 : j₂.1 < orderOf g := hord_g.symm ▸ j₂.2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
    · have hpow1 : g ^ (j₂.1 - j₁.1) = 1 := by
        apply mul_left_cancel (a := g ^ j₁.1)
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hg_eq]
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (orderOf_dvd_of_pow_eq_one hpow1)
      omega
    · have hpow1 : g ^ (j₁.1 - j₂.1) = 1 := by
        apply mul_left_cancel (a := g ^ j₂.1)
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hg_eq]
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (orderOf_dvd_of_pow_eq_one hpow1)
      omega

/-- Universal catalyst state `|ψ_k⟩ = (2^n - 1)^{-1/2} ∑_{j=0}^{2^n-2} ζ^{-jk} |C_f^j v₀⟩`
from Section 5.1 (`main.tex:431`). -/
noncomputable def catalystVec {n : ℕ} (hn : 1 ≤ n) (Cf : GL (Fin n) (ZMod 2)) (k : ℕ) :
    (Fin n → Bool) → ℂ := fun x ↦
  let N : ℕ := 2 ^ n - 1
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  ((Real.sqrt N : ℝ) : ℂ)⁻¹ *
    ∑ j : Fin N, ζ ^ (-(j.1 * k : ℤ)) *
      if x = vecBoolToZMod2.symm ((Cf ^ j.1).val *ᵥ Pi.single ⟨0, hn⟩ (1 : ZMod 2)) then 1 else 0

private lemma two_pow_sub_one_pos {n : ℕ} (hn : 1 ≤ n) : 0 < 2 ^ n - 1 := by
  have : 2 ≤ 2 ^ n := calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  omega

/-- The catalyst state `|ψ_k⟩` has unit `ℓ²` norm (`∑_x ‖ψ_k(x)‖^2 = 1`). -/
theorem catalystVec_norm_sq {n : ℕ} (hn : 1 ≤ n) (Cf : GL (Fin n) (ZMod 2))
    (hinj : Function.Injective (fun j : Fin (2 ^ n - 1) ↦
      (Cf ^ j.1).val *ᵥ Pi.single ⟨0, hn⟩ (1 : ZMod 2))) (k : ℕ) :
    ∑ x : Fin n → Bool, ‖catalystVec hn Cf k x‖ ^ 2 = 1 := by
  let N : ℕ := 2 ^ n - 1
  have hNpos : 0 < N := two_pow_sub_one_pos hn
  let orb : Fin N → Fin n → Bool :=
    fun j ↦ vecBoolToZMod2.symm ((Cf ^ j.1).val *ᵥ Pi.single ⟨0, hn⟩ (1 : ZMod 2))
  have horb_inj : Function.Injective orb := fun j₁ j₂ h ↦ hinj (vecBoolToZMod2.symm.injective h)
  have hζ_norm : ‖Complex.exp (2 * Real.pi * Complex.I / ((2 ^ n - 1 : ℕ) : ℂ))‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I / ((2 ^ n - 1 : ℕ) : ℂ) =
        ↑(2 * Real.pi / ((2 ^ n - 1 : ℕ) : ℝ)) * Complex.I := by
      push_cast; ring
    rw [heq]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsub : Finset.univ.image orb ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ horb_inj h)]
    have hterm : ∀ j : Fin N, ‖catalystVec hn Cf k (orb j)‖ ^ 2 = (N : ℝ)⁻¹ := fun j ↦ by
      dsimp only [catalystVec]
      rw [Finset.sum_eq_single j]
      · simp only [orb, ↓reduceIte, mul_one, norm_mul, norm_inv, Complex.norm_real, norm_zpow,
          hζ_norm, _root_.one_zpow]
        rw [inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      · intro j' _ hj'
        have hne : orb j ≠ orb j' := fun h ↦ hj' (horb_inj h).symm
        rw [ite_eq_right hne, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos))
  · intro x _ hx
    have hzero : catalystVec hn Cf k x = 0 := by
      dsimp only [catalystVec]
      rw [Finset.sum_eq_zero, mul_zero]
      intro j _
      have hne : x ≠ orb j := fun h ↦ hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
      rw [ite_eq_right hne, mul_zero]
    simp [hzero]

/-- Exact eigenvector property (`main.tex:431–432`): `U_{C_f} |ψ_k⟩ = ζ^k |ψ_k⟩`. -/
theorem catalystVec_is_eigenvector {n : ℕ} (hn : 1 ≤ n) (Cf : GL (Fin n) (ZMod 2))
    (hord : Cf ^ (2 ^ n - 1) = 1) (k : ℕ) :
    (cnotUnitary Cf).1 *ᵥ catalystVec hn Cf k =
      (Complex.exp (2 * Real.pi * Complex.I / ((2 ^ n - 1 : ℕ) : ℂ)) ^ k) •
        catalystVec hn Cf k := by
  let N : ℕ := 2 ^ n - 1
  have hNpos : 0 < N := two_pow_sub_one_pos hn
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζN : ζ ^ N = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
    have h : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hNne]
    rw [h, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  let orb : Fin N → Fin n → Bool :=
    fun j ↦ vecBoolToZMod2.symm ((Cf ^ j.1).val *ᵥ Pi.single ⟨0, hn⟩ (1 : ZMod 2))
  let shift : Fin N ≃ Fin N :=
    { toFun := fun j ↦ ⟨(j.1 + 1) % N, Nat.mod_lt _ hNpos⟩
      invFun := fun j ↦ ⟨(j.1 + N - 1) % N, Nat.mod_lt _ hNpos⟩
      left_inv := fun j ↦ Fin.ext (by
        dsimp only; have hj := j.2
        by_cases h : j.1 + 1 < N
        · rw [Nat.mod_eq_of_lt h, show j.1 + 1 + N - 1 = j.1 + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hj' : j.1 + 1 = N := by omega
          rw [hj', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
      right_inv := fun j ↦ Fin.ext (by
        dsimp only; have hj := j.2
        by_cases h0 : j.1 = 0
        · rw [h0, zero_add, show (N - 1) % N = N - 1 from Nat.mod_eq_of_lt (by omega),
            show N - 1 + 1 = N by omega, Nat.mod_self]
        · rw [show (j.1 + N - 1) % N = j.1 - 1 from by
              rw [show j.1 + N - 1 = (j.1 - 1) + N by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)],
            show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]) }
  funext y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single
    (vecBoolToZMod2.symm (Cf⁻¹.val *ᵥ vecBoolToZMod2 y))]
  · have hy : vecBoolToZMod2 y = Cf.val *ᵥ vecBoolToZMod2
        (vecBoolToZMod2.symm (Cf⁻¹.val *ᵥ vecBoolToZMod2 y)) := by
      have hmul : Cf.val * Cf⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
      rw [Equiv.apply_symm_apply, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [cnotUnitary_apply, ite_eq_left hy, one_mul]
    simp only [Pi.smul_apply, smul_eq_mul, catalystVec]
    change ((Real.sqrt N : ℝ) : ℂ)⁻¹ * _ = ζ ^ k * (((Real.sqrt N : ℝ) : ℂ)⁻¹ * _)
    rw [mul_left_comm (ζ ^ k) ((Real.sqrt N : ℝ) : ℂ)⁻¹]
    congr 1
    rw [Finset.mul_sum]
    have hshift_val : ∀ j : Fin N, (shift j).1 = (j.1 + 1) % N := fun _ ↦ rfl
    refine (Fintype.sum_equiv shift _ _ fun j ↦ ?_)
    have horb_shift :
        (vecBoolToZMod2.symm (Cf⁻¹.val *ᵥ vecBoolToZMod2 y) = orb j) ↔ y = orb (shift j) := by
      constructor
      · intro h
        have hmul : Cf.val * Cf⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
        have h' := congrArg (fun u ↦ Cf.val *ᵥ vecBoolToZMod2 u) h
        simp only [orb, Equiv.apply_symm_apply, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
          ← Units.val_mul, ← pow_succ'] at h'
        have hpow_eq : Cf ^ (j.1 + 1) = Cf ^ (shift j).1 := by
          rw [hshift_val]
          by_cases hlt : j.1 + 1 < N
          · rw [Nat.mod_eq_of_lt hlt]
          · have heq : j.1 + 1 = N := by have := j.2; omega
            rw [heq, Nat.mod_self, pow_zero, hord]
        rw [hpow_eq] at h'
        exact vecBoolToZMod2.injective (by simpa [orb] using h')
      · intro h
        have h' := congrArg (fun u ↦ Cf⁻¹.val *ᵥ vecBoolToZMod2 u) h
        simp only [orb, Equiv.apply_symm_apply, Matrix.mulVec_mulVec, ← Units.val_mul] at h'
        have hpow_eq : Cf⁻¹ * Cf ^ (shift j).1 = Cf ^ j.1 := by
          rw [hshift_val]
          by_cases hlt : j.1 + 1 < N
          · rw [Nat.mod_eq_of_lt hlt, pow_succ', inv_mul_cancel_left]
          · have heq : j.1 + 1 = N := by have := j.2; omega
            rw [heq, Nat.mod_self, pow_zero, mul_one]
            have h1 : Cf * Cf ^ j.1 = 1 := by rw [← pow_succ', heq, hord]
            exact eq_inv_of_mul_eq_one_right h1 |>.symm
        rw [hpow_eq] at h'
        exact vecBoolToZMod2.injective (by simpa [orb] using h')
    rw [if_congr horb_shift rfl rfl]
    split_ifs
    · simp only [mul_one]
      have hexp : ζ ^ (-(j.1 * k : ℤ)) = ζ ^ k * ζ ^ (-((shift j).1 * k : ℤ)) := by
        rw [← zpow_natCast ζ k, ← zpow_add₀ hζ_ne, hshift_val]
        by_cases hlt : j.1 + 1 < N
        · rw [Nat.mod_eq_of_lt hlt]; congr 1; push_cast; ring
        · have heq : j.1 + 1 = N := by have := j.2; omega
          rw [heq, Nat.mod_self, Nat.cast_zero, zero_mul, neg_zero, add_zero]
          have hsub : (-(j.1 * k : ℤ)) = (k : ℤ) + -(N * k : ℤ) := by
            have : (j.1 : ℤ) + 1 = (N : ℤ) := by exact_mod_cast heq
            nlinarith
          rw [hsub, zpow_add₀ hζ_ne, _root_.zpow_neg, _root_.zpow_mul, zpow_natCast ζ N, hζN,
            _root_.one_zpow, inv_one, mul_one, zpow_natCast]
      exact hexp
    · simp
  · intro x _ hx
    have hne : vecBoolToZMod2 y ≠ Cf.val *ᵥ vecBoolToZMod2 x := fun h ↦ hx (by
      have hmul : Cf⁻¹.val * Cf.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
      apply vecBoolToZMod2.injective
      rw [Equiv.apply_symm_apply, h, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec])
    rw [cnotUnitary_apply, ite_eq_right hne, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Section 5.1 universal catalysis & phase kickback (`main.tex:430–439`)**:
for any precision `0 < ε ≤ 1`, letting `n = max 3 ⌈log₂(8 / ε)⌉₊`, any primitive polynomial `f`
with companion matrix `C_f`, any `k` coprime to `2^n - 1`, and any angle `α ∈ [0, 2π)`:
1. there exist `d, d' < 2^n - 1` with `|α - 2π d / (2^n - 1)| < ε` and `d' * k ≡ d [MOD 2^n - 1]`,
2. `c(U_{C_f^{d'}})` catalyzes `R_Z(2π d / (2^n - 1))` on any control state `q` with catalyst
   `|ψ_k⟩` left invariant, approximating `R_Z(α)` within phase error `< ε`, and
3. `c(U_{C_f^{d'}})` is implemented in Toffoli-depth `1` using `2 * n - 1` clean ancillas (which
   compiles to `T`-depth `1` via `selinger_toffoli_tDepth_one`). -/
theorem catalysis_phase_kickback {ε α : ℝ} (hε0 : 0 < ε)
    (hα0 : 0 ≤ α) (hα2pi : α < 2 * Real.pi) :
    let n := max 3 ⌈Real.logb 2 (8 / ε)⌉₊
    ∃ (hn : 1 ≤ n) (Cf : GL (Fin n) (ZMod 2)),
      orderOf Cf = 2 ^ n - 1 ∧
      (∀ k : ℕ, Nat.Coprime k (2 ^ n - 1) →
        ∃ d d' : ℕ, d < 2 ^ n - 1 ∧ d' < 2 ^ n - 1 ∧
          (d' * k) % (2 ^ n - 1) = d ∧
          |α - 2 * Real.pi * (d : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ)| < ε ∧
          ‖Complex.exp (Complex.I * (2 * Real.pi * (d : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ))) -
            Complex.exp (Complex.I * α)‖ < ε ∧
          (∀ (q : Bool → ℂ),
            (controlledUnitary (cnotUnitary (Cf ^ d'))).1 *ᵥ
              (fun z : Fin (n + 1) → Bool ↦ q (z 0) * catalystVec hn Cf k (z ∘ Fin.succ)) =
            fun z : Fin (n + 1) → Bool ↦
              ((if z 0 then Complex.exp (Complex.I * (2 * Real.pi * (d : ℝ) /
                  ((2 ^ n - 1 : ℕ) : ℝ)))
                else 1) * q (z 0)) * catalystVec hn Cf k (z ∘ Fin.succ)) ∧
          (∃ (meas : Fin n ↪ Fin (2 * n - 1))
            (pre : Circuit ((n + 1) + (2 * n - 1)))
            (corr : (Fin n → Bool) → Circuit ((n + 1) + (2 * n - 1))),
            Circuit.IsOver cliffordToffoliGateSet pre ∧
            ImplementsWithXMeasurement meas pre corr (controlledUnitary (cnotUnitary (Cf ^ d'))) ∧
            toffoliDepth pre = 1 ∧
            toffoliCount pre = n)) := by
  intro n
  obtain ⟨hn3, hprec⟩ := catalysis_precision_bound hε0
  have hn1 : 1 ≤ n := by omega
  obtain ⟨f, hf0, _, _, _, hord, _⟩ := exists_primitive_poly_zmod2 hn1
  let Cf := companionGL n f hn1 hf0
  have hCf_pow : Cf ^ (2 ^ n - 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one Cf
  refine ⟨hn1, Cf, hord, fun k hcop ↦ ?_⟩
  let N : ℕ := 2 ^ n - 1
  have hNpos : 0 < N := two_pow_sub_one_pos hn1
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Pick `d = ⌊α * N / (2π)⌋₊ < N`.
  let d : ℕ := ⌊α * (N : ℝ) / (2 * Real.pi)⌋₊
  have hd_lt : d < N := by
    rw [Nat.floor_lt (by positivity)]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hd_le : (d : ℝ) ≤ α * (N : ℝ) / (2 * Real.pi) := Nat.floor_le (by positivity)
  have hd_gt : α * (N : ℝ) / (2 * Real.pi) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have herr_angle : |α - 2 * Real.pi * (d : ℝ) / (N : ℝ)| < ε := by
    have hlow : 2 * Real.pi * (d : ℝ) / (N : ℝ) ≤ α := by
      rw [div_le_iff₀ hNposR]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hd_le
      linarith
    have hhi : α - 2 * Real.pi * (d : ℝ) / (N : ℝ) < 2 * Real.pi / (N : ℝ) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hd_gt
      have h2 : α * (N : ℝ) < 2 * Real.pi * (d : ℝ) + 2 * Real.pi := by linarith
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hNposR]
      linarith
    rw [abs_of_nonneg (by linarith)]
    have hNR : (N : ℝ) = (2 : ℝ) ^ n - 1 := by
      dsimp only [N]
      rw [Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num))]
      norm_num
    have hhi' : α - 2 * Real.pi * (d : ℝ) / (N : ℝ) < 2 * Real.pi / ((2 : ℝ) ^ n - 1) := by
      rwa [← hNR]
    exact lt_trans hhi' hprec
  -- Find `d' < N` with `(d' * k) % N = d` using `Nat.Coprime k N` (invertible in `ZMod N`).
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let ku : (ZMod N)ˣ := ZMod.unitOfCoprime k hcop
  let d' : ℕ := ((d : ZMod N) * (ku⁻¹ : (ZMod N)ˣ).val).val
  have hd'_lt : d' < N := ZMod.val_lt _
  have hd'_mod : (d' * k) % N = d := by
    have hz : ((d' * k : ℕ) : ZMod N) = (d : ZMod N) := by
      push_cast
      have h1 : (d' : ZMod N) = (d : ZMod N) * (ku⁻¹ : (ZMod N)ˣ).val := ZMod.natCast_zmod_val _
      have h2 : (k : ZMod N) = ku.val := by simp [ku, ZMod.coe_unitOfCoprime]
      rw [h1, h2, mul_assoc, Units.inv_mul, mul_one]
    have hval := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt] at hval
  -- Phase error bound `‖exp(i θ₁) - exp(i θ₂)‖ ≤ |θ₁ - θ₂| < ε`.
  have herr_exp : ‖Complex.exp (Complex.I * (2 * Real.pi * (d : ℝ) / (N : ℝ))) -
      Complex.exp (Complex.I * α)‖ < ε := by
    have hnorm : ∀ θ₁ θ₂ : ℝ,
        ‖Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂)‖ ≤ |θ₁ - θ₂| := by
      intro θ₁ θ₂
      have h1 : Complex.exp (Complex.I * θ₁) - Complex.exp (Complex.I * θ₂) =
          Complex.exp (↑((θ₁ + θ₂) / 2) * Complex.I) *
            (Complex.exp (↑((θ₁ - θ₂) / 2) * Complex.I) -
              Complex.exp (-(↑((θ₁ - θ₂) / 2) * Complex.I))) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hsin : Complex.exp (↑((θ₁ - θ₂) / 2) * Complex.I) -
          Complex.exp (-(↑((θ₁ - θ₂) / 2) * Complex.I)) =
          2 * Complex.I * Real.sin ((θ₁ - θ₂) / 2) := by
        have hneg : Complex.exp (-(↑((θ₁ - θ₂) / 2) * Complex.I)) =
            Complex.cos (↑((θ₁ - θ₂) / 2)) - Complex.sin (↑((θ₁ - θ₂) / 2)) * Complex.I := by
          rw [show -(↑((θ₁ - θ₂) / 2) * Complex.I) = ↑(-((θ₁ - θ₂) / 2)) * Complex.I by
            push_cast; ring, Complex.exp_mul_I]
          simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring
        rw [Complex.exp_mul_I, hneg]
        push_cast; ring
      rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      have hsin_le := Real.abs_sin_le_abs (x := (θ₁ - θ₂) / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
      linarith
    have hle := hnorm (2 * Real.pi * (d : ℝ) / (N : ℝ)) α
    push_cast at hle
    exact lt_of_le_of_lt hle (by rwa [abs_sub_comm])
  -- Exact phase kickback on `q ⊗ |ψ_k⟩`!
  have hkick : ∀ q : Bool → ℂ,
      (controlledUnitary (cnotUnitary (Cf ^ d'))).1 *ᵥ
        (fun z : Fin (n + 1) → Bool ↦ q (z 0) * catalystVec hn1 Cf k (z ∘ Fin.succ)) =
      fun z : Fin (n + 1) → Bool ↦
        ((if z 0 then Complex.exp (Complex.I * (2 * Real.pi * (d : ℝ) / (N : ℝ)))
          else 1) * q (z 0)) * catalystVec hn1 Cf k (z ∘ Fin.succ) := by
    have heig_pow : ∀ m : ℕ, (cnotUnitary (Cf ^ m)).1 *ᵥ catalystVec hn1 Cf k =
        (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (m * k)) • catalystVec hn1 Cf k := by
      intro m; induction m with
      | zero => simp [cnotUnitary_one]
      | succ m ih =>
        rw [pow_succ', cnotUnitary_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ih,
          Matrix.mulVec_smul, catalystVec_is_eigenvector hn1 Cf hCf_pow k, smul_smul, ← pow_add]
        congr 2; ring
    have hphase_eq : Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (d' * k) =
        Complex.exp (Complex.I * (2 * Real.pi * (d : ℝ) / (N : ℝ))) := by
      have hωN : Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ N = 1 := by
        rw [← Complex.exp_nat_mul]
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
        have h : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
          field_simp [hNne]
        rw [h, Complex.exp_two_pi_mul_I]
      conv_lhs => rw [← Nat.div_add_mod (d' * k) N]
      rw [pow_add, pow_mul, hωN, one_pow, one_mul, hd'_mod, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    intro q; funext z
    rw [Matrix.mulVec, dotProduct]
    let lift : (Fin n → Bool) → Fin (n + 1) → Bool := fun v ↦ Fin.cases (z 0) v
    have hlift_inj : Function.Injective lift := fun v₁ v₂ h ↦ funext fun j ↦ by
      simpa [lift] using congrFun h j.succ
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
      cases hz0 : z 0
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [Finset.sum_eq_single (z ∘ Fin.succ)]
        · have hs : lift (z ∘ Fin.succ) ∘ Fin.succ = z ∘ Fin.succ := funext fun _ ↦ rfl
          have h0 : lift (z ∘ Fin.succ) 0 = false := hz0
          rw [controlledUnitary_apply, ite_eq_left (by simp [h0, hz0]), hs, h0]
          simp
        · intro v _ hv
          have hs : lift v ∘ Fin.succ = v := funext fun _ ↦ rfl
          have h0 : lift v 0 = false := hz0
          rw [controlledUnitary_apply, ite_eq_left (by simp [h0, hz0]), hs, h0]
          simp [Ne.symm hv]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [↓reduceIte]
        have hterm : ∀ v : Fin n → Bool,
            (controlledUnitary (cnotUnitary (Cf ^ d'))).1 z (lift v) *
              (q (lift v 0) * catalystVec hn1 Cf k (lift v ∘ Fin.succ)) =
            q true * ((cnotUnitary (Cf ^ d')).1 (z ∘ Fin.succ) v *
              catalystVec hn1 Cf k v) := fun v ↦ by
          have hs : lift v ∘ Fin.succ = v := funext fun _ ↦ rfl
          have h0 : lift v 0 = true := hz0
          rw [controlledUnitary_apply, ite_eq_left (by simp [h0, hz0]), hs, h0]
          simp only [↓reduceIte]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        have heig_z := congrFun (heig_pow d') (z ∘ Fin.succ)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hphase_eq] at heig_z
        rw [heig_z]; ring
    · intro x _ hx
      have hx0 : z 0 ≠ x 0 := by
        intro heq; apply hx; rw [Finset.mem_image]
        refine ⟨x ∘ Fin.succ, Finset.mem_univ _, funext fun j ↦ ?_⟩
        exact Fin.cases heq (fun _ ↦ rfl) j
      rw [controlledUnitary_apply, ite_eq_right hx0, zero_mul]
  exact ⟨d, d', hd_lt, hd'_lt, hd'_mod, herr_angle, herr_exp, hkick,
    controlled_cnot_depth_one hn1 (Cf ^ d')⟩

/-! ### Section 5.2: Qubit permutations and generalized swap test in Toffoli-depth 1 -/

/-- Any permutation `σ : Equiv.Perm (Fin n)` of qubits is realized by the CNOT circuit with
permutation parity matrix `permGL σ`: `U_{permGL σ} |x⟩ = |x ∘ σ⁻¹⟩` (`main.tex:445`). -/
theorem cnotUnitary_permGL_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (y x : Fin n → Bool) :
    (cnotUnitary (permGL σ)).1 y x = if y = x ∘ σ.symm then 1 else 0 := by
  rw [cnotUnitary_apply]
  have hiff : vecBoolToZMod2 y = (permGL σ).val *ᵥ vecBoolToZMod2 x ↔ y = x ∘ σ.symm := by
    constructor
    · intro h; funext i
      have hi := congrFun h i
      rw [permGL_mulVec] at hi
      exact boolToZMod2.injective hi
    · intro h; subst h; funext i
      rw [permGL_mulVec]; rfl
  rw [if_congr hiff rfl rfl]

/-- **Section 5.2 controlled qubit permutation (`main.tex:445`)**: for any `n ≥ 1` and any
permutation `σ : Equiv.Perm (Fin n)` (including `SWAP` and the generalized swap-test cyclic shift
`cyclicShiftPerm n`), `c(U_σ)` is deterministically implemented via measurement-based uncomputation
with `2 * n - 1` clean ancillas, Toffoli-depth `= 1`, and Toffoli-count `n` (improving the
`T`-depth `2` construction of Quek et al. to `T`-depth `1` via `selinger_toffoli_tDepth_one`). -/
theorem controlled_permutation_depth_one {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ∃ (meas : Fin n ↪ Fin (2 * n - 1))
      (pre : Circuit ((n + 1) + (2 * n - 1)))
      (corr : (Fin n → Bool) → Circuit ((n + 1) + (2 * n - 1))),
      Circuit.IsOver cliffordToffoliGateSet pre ∧
      ImplementsWithXMeasurement meas pre corr (controlledUnitary (cnotUnitary (permGL σ))) ∧
      toffoliDepth pre = 1 ∧
      toffoliCount pre = n :=
  controlled_cnot_depth_one hn (permGL σ)

/-! ### Section 6 footnote: Exact order-`2^k` obstruction for `GL_n(𝔽₂)` and `Sp(2n, 𝔽₂)` -/

private lemma poly_X_add_one_pow_two_pow (k : ℕ) :
    ((Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ k)) = Polynomial.X ^ (2 ^ k) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, sq]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [show (2 : (ZMod 2)[X]) = Polynomial.C (2 : ZMod 2) from rfl,
        show (2 : ZMod 2) = 0 from rfl, map_zero]
    calc (Polynomial.X ^ 2 ^ k + 1) * (Polynomial.X ^ 2 ^ k + 1)
        = (Polynomial.X ^ 2 ^ k) ^ 2 + 2 * Polynomial.X ^ 2 ^ k + 1 := by ring
      _ = Polynomial.X ^ (2 ^ k * 2) + 1 := by rw [h2, zero_mul, add_zero, ← pow_mul]

/-- **Section 6 footnote (`main.tex:451`, `GL_n(𝔽₂)` obstruction)**:
For any `n ≥ 1` and `A : GL (Fin n) (ZMod 2)`, if `A ^ (2 ^ k) = 1` then
`A ^ (2 ^ Nat.clog 2 n) = 1`; hence if `orderOf A = 2 ^ k`, then `k ≤ Nat.clog 2 n` and
`2 ^ k ≤ 2 * n` (i.e., `n ≥ q / 2` for `q = 2^k`). -/
theorem gl_zmod2_order_pow_two_bound {n k : ℕ} (hn : 1 ≤ n) (A : GL (Fin n) (ZMod 2))
    (hpow : A ^ (2 ^ k) = 1) :
    A ^ (2 ^ Nat.clog 2 n) = 1 ∧ (orderOf A = 2 ^ k → k ≤ Nat.clog 2 n ∧ 2 ^ k ≤ 2 * n) := by
  let μ : (ZMod 2)[X] := minpoly (ZMod 2) A.val
  have hroot : Polynomial.aeval A.val ((Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ k)) = 0 := by
    rw [poly_X_add_one_pow_two_pow, map_add, map_pow, Polynomial.aeval_X, map_one]
    have hAk : A.val ^ (2 ^ k) = 1 := by
      have := congrArg Units.val hpow; simpa using this
    rw [hAk]
    ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; exact CharTwo.add_self_eq_zero _
  have hdvd_pow : μ ∣ (Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ k) :=
    minpoly.dvd (ZMod 2) A.val hroot
  have hirr : Irreducible (Polynomial.X + 1 : (ZMod 2)[X]) :=
    Polynomial.irreducible_of_degree_eq_one (by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X
      · simp)
  have hμ_dvd_char : μ ∣ A.val.charpoly := Matrix.minpoly_dvd_charpoly A.val
  have hμ_deg : μ.natDegree ≤ n := by
    have hch_ne : A.val.charpoly ≠ 0 := (Matrix.charpoly_monic A.val).ne_zero
    have hle := Polynomial.natDegree_le_of_dvd hμ_dvd_char hch_ne
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hle
  obtain ⟨d, _, hassoc⟩ := (dvd_prime_pow hirr.prime (2 ^ k)).mp hdvd_pow
  have hd_le_n : d ≤ n := by
    obtain ⟨u, hu⟩ := hassoc
    have hmon : (Polynomial.X + 1 : (ZMod 2)[X]).Monic := by
      simpa using Polynomial.monic_X_add_C (1 : ZMod 2)
    have hdeg_pow : ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d).natDegree = d := by
      rw [hmon.natDegree_pow]; simp
    have hdeg_u : (u.val : (ZMod 2)[X]).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hdeg_eq : μ.natDegree = d := by
      have hμ_ne : μ ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite (ZMod 2) A.val)
      have h := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_mul hμ_ne u.ne_zero, hdeg_u, add_zero, hdeg_pow] at h
      exact h
    omega
  have hn_le_clog : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hdvd_clog : μ ∣ (Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ Nat.clog 2 n) := by
    obtain ⟨u, hu⟩ := hassoc
    exact dvd_trans ⟨u.val, hu.symm⟩ (pow_dvd_pow _ (le_trans hd_le_n hn_le_clog))
  have hA_clog : A ^ (2 ^ Nat.clog 2 n) = 1 := by
    have hev0 :
        Polynomial.aeval A.val ((Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ Nat.clog 2 n)) = 0 := by
      obtain ⟨q, hq⟩ := hdvd_clog
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    rw [poly_X_add_one_pow_two_pow, map_add, map_pow, Polynomial.aeval_X, map_one] at hev0
    apply Units.ext
    ext i j
    have hij := congrFun (congrFun hev0 i) j
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij
    have hz2 : ∀ z w : ZMod 2, z + w = 0 → z = w := by decide
    simpa using hz2 _ _ hij
  refine ⟨hA_clog, fun hord ↦ ?_⟩
  have hdvd_ord : 2 ^ k ∣ 2 ^ Nat.clog 2 n := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one hA_clog
  have hk_le : k ≤ Nat.clog 2 n := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hdvd_ord
  have hpow_le : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    by_cases hn1 : n = 1
    · subst hn1; norm_num
    · have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
      have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
        by_contra hge
        have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (not_lt.mp hge)
        omega
      have heq : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      omega
  exact ⟨hk_le, le_trans (Nat.pow_le_pow_right (by norm_num) hk_le) hpow_le⟩

/-- The `2n × 2n` block matrix in `GL (Fin (2 * n)) (ZMod 2)` associated to a symplectic matrix
`M : SymplecticMat n` (`main.tex:451`). -/
noncomputable def symplecticBlockMat {n : ℕ} (M : SymplecticMat n) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2) :=
  Matrix.of fun i j ↦
    if hi : i.1 < n then
      if hj : j.1 < n then M.A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else M.B ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩
    else
      if hj : j.1 < n then M.E ⟨i.1 - n, by omega⟩ ⟨j.1, hj⟩
      else M.D ⟨i.1 - n, by omega⟩ ⟨j.1 - n, by omega⟩

/-- Every symplectic matrix `M : SymplecticMat n` yields an invertible element of
`GL (Fin (2 * n)) (ZMod 2)` (`Sp(2n, 𝔽₂) ⊆ GL_{2n}(𝔽₂)`). -/
noncomputable def symplecticBlockGL {n : ℕ} (M : SymplecticMat n) :
    GL (Fin (2 * n)) (ZMod 2) :=
  let Minv : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2) :=
    Matrix.of fun i j ↦
      if hi : i.1 < n then
        if hj : j.1 < n then M.D.transpose ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else M.B.transpose ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩
      else
        if hj : j.1 < n then M.E.transpose ⟨i.1 - n, by omega⟩ ⟨j.1, hj⟩
        else M.A.transpose ⟨i.1 - n, by omega⟩ ⟨j.1 - n, by omega⟩
  have hsum_split : ∀ (f : Fin (2 * n) → ZMod 2),
      ∑ k : Fin (2 * n), f k =
        (∑ k : Fin n, f ⟨k.1, by omega⟩) + ∑ k : Fin n, f ⟨k.1 + n, by omega⟩ := by
    intro f
    have h1 := Fin.sum_univ_add (a := n) (b := n) (f := fun k : Fin (n + n) ↦ f ⟨k.1, by omega⟩)
    have heq : ∑ k : Fin (2 * n), f k = ∑ k : Fin (n + n), f ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega : 2 * n = n + n)) _ _ fun _ ↦ rfl
    rw [heq, h1]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by simp [Fin.natAdd, Nat.add_comm]
  have h2z : ∀ X : Matrix (Fin n) (Fin n) (ZMod 2), X + X = 0 := fun X ↦ by
    ext a b; exact CharTwo.add_self_eq_zero _
  have hmul : symplecticBlockMat M * Minv = 1 := by
    ext i j
    rw [Matrix.mul_apply, hsum_split]
    have hBA : M.A * M.B.transpose + M.B * M.A.transpose = 0 := by
      simpa [Matrix.transpose_mul, h2z] using congrArg (M.A * M.B.transpose + ·) M.sym_AB
    have hED : M.E * M.D.transpose + M.D * M.E.transpose = 0 := by
      simpa [Matrix.transpose_mul, h2z] using congrArg (M.E * M.D.transpose + ·) M.sym_ED
    have hDA : M.E * M.B.transpose + M.D * M.A.transpose = 1 := by
      have h := congrArg Matrix.transpose M.orth_row
      simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, add_comm] using h
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;>
      simp only [symplecticBlockMat, Minv, Matrix.of_apply, hi, hj, ↓reduceDIte,
        show ∀ k : Fin n, ¬(k.1 + n < n) from fun k ↦ by omega,
        show ∀ k : Fin n, k.1 + n - n = k.1 from fun k ↦ by omega,
        show ∀ k : Fin n, k.1 < n from fun k ↦ k.2, Matrix.one_apply]
    · have hij : i = j ↔ (⟨i.1, hi⟩ : Fin n) = ⟨j.1, hj⟩ := by simp [Fin.ext_iff]
      rw [if_congr hij rfl rfl]
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun M.orth_row ⟨i.1, hi⟩) ⟨j.1, hj⟩
    · rw [ite_eq_right (show i ≠ j from fun h ↦ hj (h ▸ hi))]
      simpa [Matrix.add_apply, Matrix.mul_apply] using
        congrFun (congrFun hBA ⟨i.1, hi⟩) ⟨j.1 - n, by omega⟩
    · rw [ite_eq_right (show i ≠ j from fun h ↦ hi (h.symm ▸ hj))]
      simpa [Matrix.add_apply, Matrix.mul_apply] using
        congrFun (congrFun hED ⟨i.1 - n, by omega⟩) ⟨j.1, hj⟩
    · have hij : i = j ↔ (⟨i.1 - n, by omega⟩ : Fin n) = ⟨j.1 - n, by omega⟩ := by
        simp only [Fin.ext_iff]; omega
      rw [if_congr hij rfl rfl]
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
        congrFun (congrFun hDA ⟨i.1 - n, by omega⟩) ⟨j.1 - n, by omega⟩
  have hmul' : Minv * symplecticBlockMat M = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin (2 * n)))).mp hmul
  ⟨symplecticBlockMat M, Minv, hmul, hmul'⟩

/-- **Section 6 symplectic obstruction (`main.tex:451`)**: for any `n ≥ 1`, `M : SymplecticMat n`,
and `k : ℕ`, if `orderOf (symplecticBlockGL M) = 2 ^ k`, then `2 ^ k ≤ 4 * n` (i.e., `n ≥ q / 4`
for `q = 2^k`). -/
theorem symplectic_order_pow_two_bound {n k : ℕ} (hn : 1 ≤ n) (M : SymplecticMat n)
    (hord : orderOf (symplecticBlockGL M) = 2 ^ k) :
    2 ^ k ≤ 4 * n := by
  have hpow : (symplecticBlockGL M) ^ (2 ^ k) = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one _
  have h := (gl_zmod2_order_pow_two_bound (by omega : 1 ≤ 2 * n) (symplecticBlockGL M) hpow).2 hord
  omega

/-! ### Intended-domain joint non-vacuity witnesses -/

/-- Non-degenerate 3-qubit witness: the 3-cycle `A₃ = permGL (swap 1 2 * swap 0 1) ∈ GL_3(𝔽₂)`
is non-identity (`A₃ ≠ 1`), has a `PrimaryRCF`, and jointly satisfies Theorems 1, 2, 3, 4, 7, 8
and Lemma 8 (`card_genStab_controlled_cnot`). -/
theorem witness_nontrivial_cnot_three_qubit :
    let A₃ : GL (Fin 3) (ZMod 2) := permGL (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)
    A₃ ≠ 1 ∧
    (∃ rcf : PrimaryRCF A₃.val,
      (∃ W₂ : Circuit 4,
        Circuit.IsOver cliffordToffoliGateSet W₂ ∧
        Circuit.matrix W₂ = controlledUnitary (cnotUnitary A₃) ∧
        toffoliCount W₂ = 3 - (Finset.univ.filter fun i : Fin rcf.numBlocks ↦
          rcf.irred i = Polynomial.X + 1).card) ∧
      (∃ W₃ : Circuit 4,
        Circuit.IsOver cliffordToffoliGateSet W₃ ∧
        Circuit.matrix W₃ = controlledUnitary (cnotUnitary A₃) ∧
        toffoliDepth W₃ ≤ 12 ∧ toffoliCount W₃ ≤ 6) ∧
      (∃ (meas : Fin 3 ↪ Fin 5) (pre : Circuit (4 + 5))
        (corr : (Fin 3 → Bool) → Circuit (4 + 5)),
        Circuit.IsOver cliffordToffoliGateSet pre ∧
        ImplementsWithXMeasurement meas pre corr (controlledUnitary (cnotUnitary A₃)) ∧
        toffoliDepth pre = 1 ∧ toffoliCount pre = 3) ∧
      (genStab (controlledUnitary (cnotUnitary A₃))).card =
        2 ^ (2 * Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (A₃.val + 1))) + 1)) := by
  intro A₃
  have hne : A₃ ≠ 1 := by
    intro h
    have h0 := congrFun
      (congrArg (fun M : GL (Fin 3) (ZMod 2) ↦ M.val *ᵥ Pi.single (0 : Fin 3) (1 : ZMod 2)) h) 2
    rw [Units.val_one, Matrix.one_mulVec] at h0
    simp only [A₃, permGL_mulVec] at h0
    have hinv : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹) 2 = 0 := by
      decide
    rw [hinv] at h0
    simp at h0
  obtain ⟨rcf⟩ := generalized_jordan_normal_form A₃.val
  obtain ⟨W₂, h2o, h2m, h2c, _⟩ := controlled_cnot_approx_optimal A₃ rcf
  obtain ⟨W₃, h3o, h3m, h3d, h3c⟩ := controlled_cnot_constant_depth A₃
  obtain ⟨meas, pre, corr, h4o, h4i, h4d, h4c⟩ := controlled_cnot_depth_one (by omega) A₃
  exact ⟨hne, rcf, ⟨W₂, h2o, h2m, h2c⟩, ⟨W₃, h3o, h3m, h3d, h3c⟩,
    ⟨meas, pre, corr, h4o, h4i, h4d, h4c⟩, card_genStab_controlled_cnot hne⟩

/-- Non-degenerate 4-qubit Clifford+T witness: a genuine 4-qubit Clifford+T circuit `C₄` with
`H`, `CNOT`, and two `T` gates (`tDepth C₄ = 1`, `tCount C₄ = 2`) jointly instantiating Theorem 6
(`controlled_cliffordT_constant_overhead`) alongside Theorem 5 on its Clifford prefix. -/
theorem witness_nontrivial_cliffordT_four_qubit :
    let C_cl : Circuit 4 := [placedH (0 : Fin 4), placedCNOT (0 : Fin 4) 1 (by decide)]
    let C₄ : Circuit 4 := C_cl ++ [placedT (0 : Fin 4), placedT (2 : Fin 4)]
    Circuit.IsOver cliffordGateSet C_cl ∧
    Circuit.IsOver cliffordTGateSet C₄ ∧
    tDepth C₄ = 1 ∧
    tCount C₄ = 2 ∧
    (∃ W₅ : Circuit 5,
      Circuit.IsOver cliffordTGateSet W₅ ∧
      Circuit.matrix W₅ = controlledUnitary C_cl.matrix ∧
      tDepth W₅ ≤ 280 ∧ tCount W₅ ≤ 182 * 4) ∧
    (∃ W₆ : Circuit 5,
      Circuit.IsOver cliffordTGateSet W₆ ∧
      Circuit.matrix W₆ = controlledUnitary C₄.matrix ∧
      tDepth W₆ ≤ 336 * 1 + 67 ∧ tCount W₆ ≤ 106 * 2 + 37 * 4) := by
  intro C_cl C₄
  have hcl : Circuit.IsOver cliffordGateSet C_cl :=
    isOver_cons (placedH_mem_clifford _)
      (isOver_cons (placedCNOT_mem_clifford _ _ _) (isOver_nil _))
  have hT2 : Circuit.IsOver cliffordTGateSet [placedT (0 : Fin 4), placedT (2 : Fin 4)] :=
    isOver_cons (placedT_mem_cliffordT _)
      (isOver_cons (placedT_mem_cliffordT _) (isOver_nil _))
  have hct : Circuit.IsOver cliffordTGateSet C₄ :=
    isOver_append (isOver_mono cliffordGateSet_subset_cliffordT hcl) hT2
  have hd_cl : gateDepth tOnlySet C_cl = 0 :=
    gateDepth_eq_zero_of_disjoint hcl disjoint_clifford_tOnly
  have hd_T2 : gateDepth tOnlySet [placedT (0 : Fin 4), placedT (2 : Fin 4)] ≤ 1 := by
    have hdisj : ∀ g₁ ∈ ([placedT (0 : Fin 4)] : Circuit 4),
        ∀ g₂ ∈ ([placedT (2 : Fin 4)] : Circuit 4), ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂ := by
      intro g₁ hg₁ g₂ hg₂ i₁ i₂
      simp only [List.mem_singleton] at hg₁ hg₂; subst hg₁; subst hg₂
      rw [placedT_wires_eq, placedT_wires_eq]; decide
    have h1 := gateDepth_append_disjoint tOnlySet hdisj
    have h2 := gateDepth_singleton_le tOnlySet (placedT (0 : Fin 4))
    have h3 := gateDepth_singleton_le tOnlySet (placedT (2 : Fin 4))
    change gateDepth tOnlySet ([placedT (0 : Fin 4)] ++ [placedT (2 : Fin 4)]) ≤ 1
    omega
  have hd4 : tDepth C₄ = 1 := by
    have hle : gateDepth tOnlySet C₄ ≤ 1 := by
      have := gateDepth_append_le tOnlySet C_cl [placedT (0 : Fin 4), placedT (2 : Fin 4)]
      dsimp only [C₄]; omega
    have hge : 1 ≤ gateDepth tOnlySet C₄ := by
      have hmem : placedT (0 : Fin 4) ∈ C₄ := by simp [C₄]
      exact le_trans
        (one_le_depthVec_of_mem tOnlySet hmem (placedT_mem_tOnly _) (exists_wire_placedT _))
        (depthVec_le_gateDepth tOnlySet C₄ 0)
    exact le_antisymm hle hge
  have hc4 : tCount C₄ = 2 := by
    have hc_cl := tCount_eq_zero_of_disjoint hcl disjoint_clifford_tOnly
    have hcT : ∀ q : Fin 4, tCount [placedT q] = 1 := fun q ↦
      tCount_singleton_of_mem (placedT_mem_tOnly q)
    change tCount (C_cl ++ ([placedT (0 : Fin 4)] ++ [placedT (2 : Fin 4)])) = 2
    simp only [tCount_append, hc_cl, hcT]
  obtain ⟨W₅, h5⟩ := controlled_clifford_constant_depth (by omega : 3 ≤ 4) hcl
  obtain ⟨W₆, h6o, h6m, h6d, h6c⟩ := controlled_cliffordT_constant_overhead (by omega : 4 ≤ 4) hct
  rw [hd4] at h6d
  rw [hc4] at h6c
  exact ⟨hcl, hct, hd4, hc4, ⟨W₅, h5⟩, ⟨W₆, h6o, h6m, h6d, h6c⟩⟩

end Papers.arxiv_2512_24982
