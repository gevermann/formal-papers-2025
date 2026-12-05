module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra Akbulut, Ilmar Gahramanov, Anıl
   Kahraman, Mustafa Mullahasanoglu, Yaren Yıldırım, "Bailey chain approach to 2d
   $\mathcal{N}=(0,2)$ dualities", arXiv:2510.19713 (v1), https://arxiv.org/abs/2510.19713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19713.BaileyChain
import PaperLib.NumberTheory.QSeries.ThetaIdentities

/-!
# Iterated $SU(2)$ Bailey Operators and Repaired Quiver $N$-Integral Identity

This module formalizes the iterated Bailey-operator construction (`main.tex:211–228`) and the
repaired quiver elliptic genus identity Eq. (3) (`\eqref{N-integral}`, `main.tex:131–145`) of
`arXiv:2510.19713v1`:

1. **$N$-fold Bailey operator composition (`main.tex:211–228`)**: `iterMOp`, `tailProd`,
   `iterMOp_eq_mOp_prod`, `iterKernelInt`, and `iterMOp_kernel_integral_repaired` prove that
   iterating $M(s_1)_{z_0; z_1} \cdots M(s_N)_{z_{N-1}; z_N}$ collapses to
   $M(\prod_{i=1}^N s_i)_{z_0; z_N}$ and restores the missing $(q;q)_\infty^2 / 2$ factor on the
   right-hand side of `main.tex:223–225`.
2. **Repaired quiver integral Eq. (3) (`\eqref{N-integral}`, `main.tex:131–145`)**:
   `quiverIntegral`, `quiver_N_integral_repaired`, `quiverIntegral_eq_iterMOp`, and
   `quiver_N2_annulus_witness` prove the $(N-1)$-fold elliptic genus identity recursively from
   `decoration_equation` and identify it with the iterated Bailey operator, repairing the
   $(q;q)_\infty^{2N}/2^N \mapsto (q;q)_\infty^{2(N-1)}/2^{N-1}$ and
   $\prod s_N^2 \mapsto \prod s_i^2$ discrepancies.

## Main declarations

* `Papers.arxiv_2510_19713.iterMOp`, `tailProd`, `iterMOp_eq_mOp_prod`
* `Papers.arxiv_2510_19713.iterKernelInt`, `iterMOp_kernel_integral_repaired`
* `Papers.arxiv_2510_19713.quiverIntegral`, `quiverIntegral_eq_iterMOp`,
  `quiver_N_integral_repaired`, `quiver_N2_annulus_witness`

## Source correspondence

* `main.tex` (`arXiv:2510.19713v1`):
  - Lines 131–145: `quiverIntegral`, `quiverIntegral_eq_iterMOp`,
    `quiver_N_integral_repaired`, `quiver_N2_annulus_witness`.
  - Lines 211–228: `iterMOp`, `tailProd`, `iterMOp_eq_mOp_prod`, `iterKernelInt`,
    `iterMOp_kernel_integral_repaired`.

## Formalization Notes

* `\eqref{N-integral}` (`main.tex:133–138`) writes $(q;q)_\infty^{2N}/2^N$ instead of
  $(q;q)_\infty^{2(N-1)}/2^{N-1}$ and $\prod_{i=1}^N s_N^2$ instead of $\prod_{i=1}^N s_i^2$;
  `main.tex:223–225` omits $(q;q)_\infty^2 / 2$ on the right-hand side. Counterexamples refuting
  both literal formulas are proved in `Errata.lean`.
-/

public section

open Complex Filter Topology Metric Set Function

namespace Papers.arxiv_2510_19713

/-! ### Shared norm-exclusion helpers -/

section Helpers

private lemma ne_zpow_of_norm_mem_Ioo' {q w : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hw : (‖q‖ < ‖w‖ ∧ ‖w‖ < 1) ∨ (1 < ‖w‖ ∧ ‖w‖ < ‖q‖⁻¹)) :
    ∀ k : ℤ, w ≠ q ^ k := by
  intro k hk
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hm : 1 ≤ (-k).toNat := by omega
    have hkeq : k = -((-k).toNat : ℤ) := by omega
    have hqm : ‖q‖ ^ (-k).toNat ≤ ‖q‖ := by
      calc ‖q‖ ^ (-k).toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hm
        _ = ‖q‖ := pow_one _
    have hle : ‖q‖⁻¹ ≤ ‖q ^ k‖ := by
      rw [hkeq, zpow_neg, zpow_natCast, norm_inv, norm_pow]
      exact (inv_le_inv₀ hq0 (pow_pos hq0 _)).mpr hqm
    rw [← hk] at hle
    rcases hw with ⟨_, h1⟩ | ⟨_, h2⟩
    · have h1le : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hq0).mpr hq1
      linarith
    · linarith
  · simp only [zpow_zero] at hk
    rw [hk, norm_one] at hw
    rcases hw with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
  · have hm : 1 ≤ k.toNat := by omega
    have hkeq : k = (k.toNat : ℤ) := by omega
    have hqm : ‖q‖ ^ k.toNat ≤ ‖q‖ := by
      calc ‖q‖ ^ k.toNat ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hm
        _ = ‖q‖ := pow_one _
    have hle : ‖q ^ k‖ ≤ ‖q‖ := by
      rw [hkeq, zpow_natCast, norm_pow]
      exact hqm
    rw [← hk] at hle
    rcases hw with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith

private lemma neg_one_ne_zpow_of_norm_lt_one' {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (k : ℤ) :
    (-1 : ℂ) ≠ q ^ k := by
  intro hk
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have hm : 1 ≤ (-k).toNat := by omega
    have hkeq : k = -((-k).toNat : ℤ) := by omega
    have hle : 1 < ‖q ^ k‖ := by
      rw [hkeq, zpow_neg, zpow_natCast, norm_inv, norm_pow]
      exact (one_lt_inv₀ (pow_pos hq0 _)).mpr (pow_lt_one₀ hq0.le hq1 (by omega))
    rw [← hk, norm_neg, norm_one] at hle
    linarith
  · rw [zpow_zero] at hk
    norm_num at hk
  · have hm : 1 ≤ k.toNat := by omega
    have hkeq : k = (k.toNat : ℤ) := by omega
    have hlt : ‖q ^ k‖ < 1 := by
      rw [hkeq, zpow_natCast, norm_pow]
      exact pow_lt_one₀ hq0.le hq1 (by omega)
    rw [← hk, norm_neg, norm_one] at hlt
    linarith

private lemma forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

end Helpers

/-! ### Iterated $SU(2)$ Bailey operators (`main.tex:211–228`) -/

section IteratedMOp

/-- Iterated composition of `n` concrete $SU(2)$ Bailey operators
$M(s_0)_{z_0; z_1} \cdots M(s_{n-1})_{z_{n-1}; z_n} f(z_n)$ (`main.tex:214`). -/
noncomputable def iterMOp (q : ℂ) : (n : ℕ) → (Fin n → ℂ) → (Fin n → TauCeti.Contour.Cycle) →
    (ℂ → ℂ) → ℂ → ℂ
  | 0, _, _, f, z => f z
  | n + 1, s, C, f, z =>
    mOp q (s 0) (C 0) (iterMOp q n (fun i ↦ s i.succ) (fun i ↦ C i.succ) f) z

/-- Base case evaluation of `iterMOp` at `0`. -/
@[simp]
theorem iterMOp_zero (q : ℂ) (s : Fin 0 → ℂ) (C : Fin 0 → TauCeti.Contour.Cycle)
    (f : ℂ → ℂ) (z : ℂ) :
    iterMOp q 0 s C f z = f z := by
  rfl

/-- Step evaluation of `iterMOp` at `n + 1`. -/
theorem iterMOp_succ (q : ℂ) (n : ℕ) (s : Fin (n + 1) → ℂ)
    (C : Fin (n + 1) → TauCeti.Contour.Cycle) (f : ℂ → ℂ) (z : ℂ) :
    iterMOp q (n + 1) s C f z =
      mOp q (s 0) (C 0) (iterMOp q n (fun i ↦ s i.succ) (fun i ↦ C i.succ) f) z := by
  rfl

/-- Tail product `∏ j : Fin n, if i ≤ j then s j else 1` of parameters starting at index `i`. -/
def tailProd {n : ℕ} (s : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∏ j : Fin n, if i ≤ j then s j else 1

/-- Defining formula for `tailProd`. -/
theorem tailProd_def {n : ℕ} (s : Fin n → ℂ) (i : Fin n) :
    tailProd s i = ∏ j : Fin n, if i ≤ j then s j else 1 := by
  rfl

private lemma tailProd_zero {n : ℕ} (s : Fin n → ℂ) (h0 : 0 < n) :
    tailProd s ⟨0, h0⟩ = ∏ j : Fin n, s j := by
  dsimp only [tailProd]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd (show (⟨0, h0⟩ : Fin n) ≤ j from Nat.zero_le j.val) h

private lemma tailProd_succ {n : ℕ} (s : Fin (n + 1) → ℂ) (i : Fin n) :
    tailProd (fun k : Fin n ↦ s k.succ) i = tailProd s i.succ := by
  dsimp only [tailProd]
  rw [Fin.prod_univ_succ]
  have h0 : ¬ i.succ ≤ (0 : Fin (n + 1)) := by
    intro hle
    have : i.succ.val ≤ 0 := hle
    simp only [Fin.val_succ] at this
    omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, one_mul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hiff : i ≤ j ↔ i.succ ≤ j.succ := Fin.succ_le_succ_iff.symm
  simp only [hiff]

private lemma tailProd_inv {n : ℕ} (s : Fin n → ℂ) (i : Fin n) :
    tailProd (fun j ↦ (s j)⁻¹) i = (tailProd s i)⁻¹ := by
  dsimp only [tailProd]
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Collapse of `N = n + 1` iterated $SU(2)$ Bailey operators to a single operator with parameter
product `∏ i, s i` (`main.tex:214–215`). -/
theorem iterMOp_eq_mOp_prod {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ∀ (n : ℕ) (s : Fin (n + 1) → ℂ) (C : Fin (n + 1) → TauCeti.Contour.Cycle)
      (f : ℂ → ℂ) (z₀ : ℂ),
      (∀ i, s i ≠ 0) →
      (∀ i, TauCeti.qTheta q ((tailProd s i)⁻¹ ^ 2) ≠ 0) →
      (∀ i, TauCeti.qTheta q ((s i)⁻¹ ^ 2) ≠ 0) →
      z₀ ≠ 0 →
      (∀ i : Fin n, ∀ z ∈ (C i.castSucc).trace, z ≠ 0) →
      (∀ x ∈ (C (Fin.last n)).trace, x ≠ 0) →
      ContinuousOn f (C (Fin.last n)).trace →
      (∀ (k : Fin n),
        let zSet : Set ℂ := if k.val = 0 then {z₀} else
          (C ⟨k.val - 1, by omega⟩).trace
        ∀ zL ∈ zSet, ∀ x ∈ (C (Fin.last n)).trace,
          let a := ![(s k.castSucc)⁻¹ * zL, (s k.castSucc)⁻¹ * zL⁻¹,
            (tailProd s k.succ)⁻¹ * x, (tailProd s k.succ)⁻¹ * x⁻¹]
          (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m) ∧
          (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m) ∧
          IsPositivePoleCycle q a (C k.castSucc)) →
      iterMOp q (n + 1) s C f z₀ = mOp q (∏ i : Fin (n + 1), s i) (C (Fin.last n)) f z₀ := by
  intro n
  induction n with
  | zero =>
    intro s C f z₀ _ _ _ _ _ _ _ _
    simp only [iterMOp, Fin.last_zero]
    rw [Fin.prod_univ_one]
  | succ n ih =>
    intro s C f z₀ hs hθtail hθs hz₀ hz_tr hx_tr hf hadm
    let s' : Fin (n + 1) → ℂ := fun i ↦ s i.succ
    let C' : Fin (n + 1) → TauCeti.Contour.Cycle := fun i ↦ C i.succ
    have hs' : ∀ i, s' i ≠ 0 := fun i ↦ hs i.succ
    have hθtail' : ∀ i, TauCeti.qTheta q ((tailProd s' i)⁻¹ ^ 2) ≠ 0 := fun i ↦ by
      simpa [s', tailProd_succ] using hθtail i.succ
    have hθs' : ∀ i, TauCeti.qTheta q ((s' i)⁻¹ ^ 2) ≠ 0 := fun i ↦ hθs i.succ
    have hz_tr' : ∀ i : Fin n, ∀ z ∈ (C' i.castSucc).trace, z ≠ 0 := fun i z hz ↦
      hz_tr i.succ z hz
    have hx_tr' : ∀ x ∈ (C' (Fin.last n)).trace, x ≠ 0 := fun x hx ↦
      hx_tr x (by simpa [C', Fin.succ_last] using hx)
    have hf' : ContinuousOn f (C' (Fin.last n)).trace := by
      simpa [C', Fin.succ_last] using hf
    have hinner : Set.EqOn
        (iterMOp q (n + 1) s' C' f)
        (mOp q (∏ i : Fin (n + 1), s' i) (C (Fin.last (n + 1))) f) (C 0).trace := by
      intro w hw
      have hw0 : w ≠ 0 := hz_tr 0 w hw
      have hadm' : ∀ (k : Fin n),
          let zSet' : Set ℂ := if k.val = 0 then {w} else
            (C' ⟨k.val - 1, by omega⟩).trace
          ∀ zL ∈ zSet', ∀ x ∈ (C' (Fin.last n)).trace,
            let a := ![(s' k.castSucc)⁻¹ * zL, (s' k.castSucc)⁻¹ * zL⁻¹,
              (tailProd s' k.succ)⁻¹ * x, (tailProd s' k.succ)⁻¹ * x⁻¹]
            (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m) ∧
            (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m) ∧
            IsPositivePoleCycle q a (C' k.castSucc) := by
        intro k zSet' zL hzL x hx
        have hstep := hadm k.succ
        have hx' : x ∈ (C (Fin.last (n + 1))).trace := by
          simpa [C', Fin.succ_last] using hx
        have hzL_mem : zL ∈ if k.succ.val = 0 then {z₀} else
            (C ⟨k.succ.val - 1, by omega⟩).trace := by
          dsimp only [zSet'] at hzL
          split_ifs with hk0
          · exact absurd hk0 (Nat.succ_ne_zero k.val)
          · split_ifs at hzL with hkval
            · rw [Set.mem_singleton_iff] at hzL
              subst hzL
              simpa [hkval] using hw
            · have hidx : (⟨k.succ.val - 1, by omega⟩ : Fin (n + 2)) =
                  (⟨k.val - 1, by omega⟩ : Fin (n + 1)).succ := by
                ext; simp; omega
              rw [hidx]
              exact hzL
        have hres := hstep zL hzL_mem x hx'
        simpa [s', C', tailProd_succ] using hres
      have hih := ih s' C' f w hs' hθtail' hθs' hw0 hz_tr' hx_tr' hf' hadm'
      simpa [C', Fin.succ_last] using hih
    rw [iterMOp, mOp_congr hinner z₀]
    have hadm0 := hadm 0 z₀ (by simp)
    have hprod_eq : ∏ i : Fin (n + 1), s' i = tailProd s (Fin.succ 0) := by
      rw [← tailProd_zero s' (Nat.succ_pos n), tailProd_succ]
      rfl
    have hθR : TauCeti.qTheta q ((∏ i : Fin (n + 1), s' i)⁻¹ ^ 2) ≠ 0 := by
      rw [hprod_eq]
      exact hθtail 1
    have hsep0 : ∀ x ∈ (C (Fin.last (n + 1))).trace, ∀ i j : Fin 4, i ≠ j → ∀ m : ℤ,
        ![(s 0)⁻¹ * z₀, (s 0)⁻¹ * z₀⁻¹, (∏ i : Fin (n + 1), s' i)⁻¹ * x,
          (∏ i : Fin (n + 1), s' i)⁻¹ * x⁻¹] i ≠
        ![(s 0)⁻¹ * z₀, (s 0)⁻¹ * z₀⁻¹, (∏ i : Fin (n + 1), s' i)⁻¹ * x,
          (∏ i : Fin (n + 1), s' i)⁻¹ * x⁻¹] j * q ^ m := fun x hx ↦ by
      simpa [hprod_eq] using (hadm0 x hx).1
    have hprod0 : ∀ x ∈ (C (Fin.last (n + 1))).trace, ∀ i j : Fin 4, i ≠ j → ∀ m : ℤ,
        ![(s 0)⁻¹ * z₀, (s 0)⁻¹ * z₀⁻¹, (∏ i : Fin (n + 1), s' i)⁻¹ * x,
          (∏ i : Fin (n + 1), s' i)⁻¹ * x⁻¹] i *
        ![(s 0)⁻¹ * z₀, (s 0)⁻¹ * z₀⁻¹, (∏ i : Fin (n + 1), s' i)⁻¹ * x,
          (∏ i : Fin (n + 1), s' i)⁻¹ * x⁻¹] j ≠ q ^ m := fun x hx ↦ by
      simpa [hprod_eq] using (hadm0 x hx).2.1
    have hC0 : ∀ x ∈ (C (Fin.last (n + 1))).trace, IsPositivePoleCycle q
        ![(s 0)⁻¹ * z₀, (s 0)⁻¹ * z₀⁻¹, (∏ i : Fin (n + 1), s' i)⁻¹ * x,
          (∏ i : Fin (n + 1), s' i)⁻¹ * x⁻¹] (C 0) := fun x hx ↦ by
      simpa [hprod_eq] using (hadm0 x hx).2.2
    have hm := mOp_comp_eq_of_swap hq0 hq1 (hs 0)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs' i) hz₀ (hθs 0) hθR hx_tr hf
      hsep0 hprod0 hC0
    rw [hm, Fin.prod_univ_succ s]

/-- Explicit `n`-fold nested contour integral matching the left-hand side of `main.tex:221`
(without the `(eulerSqHalf q) ^ n` prefactor) against a test function `f`. -/
noncomputable def iterKernelInt (q : ℂ) : (n : ℕ) → (Fin n → ℂ) →
    (Fin n → TauCeti.Contour.Cycle) → (ℂ → ℂ) → ℂ → ℂ
  | 0, _, _, f, z => f z
  | n + 1, s, C, f, z =>
    normContourInt (fun w ↦
      TauCeti.qTheta q (s 0 ^ 2) * (thetaPm q (w ^ 2) / thetaBipm q (s 0) z w) *
        iterKernelInt q n (fun i ↦ s i.succ) (fun i ↦ C i.succ) f w) (C 0)

/-- Base case evaluation of `iterKernelInt` at `0`. -/
@[simp]
theorem iterKernelInt_zero (q : ℂ) (s : Fin 0 → ℂ) (C : Fin 0 → TauCeti.Contour.Cycle)
    (f : ℂ → ℂ) (z : ℂ) :
    iterKernelInt q 0 s C f z = f z := by
  rfl

/-- Step evaluation of `iterKernelInt` at `n + 1`. -/
theorem iterKernelInt_succ (q : ℂ) (n : ℕ) (s : Fin (n + 1) → ℂ)
    (C : Fin (n + 1) → TauCeti.Contour.Cycle) (f : ℂ → ℂ) (z : ℂ) :
    iterKernelInt q (n + 1) s C f z =
      normContourInt (fun w ↦
        TauCeti.qTheta q (s 0 ^ 2) * (thetaPm q (w ^ 2) / thetaBipm q (s 0) z w) *
          iterKernelInt q n (fun i ↦ s i.succ) (fun i ↦ C i.succ) f w) (C 0) := by
  rfl

private lemma iterMOp_inv_eq_euler_pow_mul_iterKernelInt (q : ℂ) :
    ∀ (n : ℕ) (s : Fin n → ℂ) (C : Fin n → TauCeti.Contour.Cycle) (f : ℂ → ℂ) (z : ℂ),
      iterMOp q n (fun i ↦ (s i)⁻¹) C f z = (eulerSqHalf q) ^ n * iterKernelInt q n s C f z := by
  intro n
  induction n with
  | zero => intro s C f z; simp [iterMOp, iterKernelInt]
  | succ n ih =>
    intro s C f z
    rw [iterMOp, iterKernelInt, mOp_def]
    have hcongr : normContourInt
        (fun x ↦ thetaPm q (x ^ 2) / thetaBipm q (s 0) z x *
          iterMOp q n (fun i ↦ (s i.succ)⁻¹) (fun i ↦ C i.succ) f x) (C 0) =
        (eulerSqHalf q) ^ n *
          normContourInt (fun w ↦
            thetaPm q (w ^ 2) / thetaBipm q (s 0) z w *
              iterKernelInt q n (fun i ↦ s i.succ) (fun i ↦ C i.succ) f w) (C 0) := by
      rw [← normContourInt_const_mul]
      refine normContourInt_congr fun x _ ↦ ?_
      rw [ih (fun i ↦ s i.succ) (fun i ↦ C i.succ) f x]
      ring
    rw [inv_inv, hcongr, show TauCeti.qTheta q (s 0 ^ 2) * eulerSqHalf q *
        ((eulerSqHalf q) ^ n * normContourInt (fun w ↦
          thetaPm q (w ^ 2) / thetaBipm q (s 0) z w *
            iterKernelInt q n (fun i ↦ s i.succ) (fun i ↦ C i.succ) f w) (C 0)) =
        (eulerSqHalf q) ^ (n + 1) * (TauCeti.qTheta q (s 0 ^ 2) * normContourInt (fun w ↦
          thetaPm q (w ^ 2) / thetaBipm q (s 0) z w *
            iterKernelInt q n (fun i ↦ s i.succ) (fun i ↦ C i.succ) f w) (C 0)) by
        rw [pow_succ']; ring,
      ← normContourInt_const_mul]
    congr 1
    refine normContourInt_congr fun w _ ↦ ?_
    ring

/-- Repaired $N$-fold Bailey-operator kernel integral identity (`main.tex:218–226`): restores the
missing `eulerSqHalf q` factor on the right-hand side of `main.tex:223–225` and simplifies
$\theta_q((\prod_{i=0}^n s_i)^2) = \theta_q(q / \prod_{i=0}^n s_i^2)$. -/
theorem iterMOp_kernel_integral_repaired {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (n : ℕ) (s : Fin (n + 1) → ℂ) (C : Fin (n + 1) → TauCeti.Contour.Cycle)
    (f : ℂ → ℂ) (z₀ : ℂ)
    (hs : ∀ i, s i ≠ 0)
    (hθtail : ∀ i, TauCeti.qTheta q ((tailProd s i) ^ 2) ≠ 0)
    (hθs : ∀ i, TauCeti.qTheta q (s i ^ 2) ≠ 0)
    (hz₀ : z₀ ≠ 0)
    (hz_tr : ∀ i : Fin n, ∀ z ∈ (C i.castSucc).trace, z ≠ 0)
    (hx_tr : ∀ x ∈ (C (Fin.last n)).trace, x ≠ 0)
    (hf : ContinuousOn f (C (Fin.last n)).trace)
    (hadm : ∀ (k : Fin n),
      let zSet : Set ℂ := if k.val = 0 then {z₀} else
        (C ⟨k.val - 1, by omega⟩).trace
      ∀ zL ∈ zSet, ∀ x ∈ (C (Fin.last n)).trace,
        let a := ![s k.castSucc * zL, s k.castSucc * zL⁻¹,
          tailProd s k.succ * x, tailProd s k.succ * x⁻¹]
        (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m) ∧
        (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m) ∧
        IsPositivePoleCycle q a (C k.castSucc)) :
    (eulerSqHalf q) ^ (n + 1) * iterKernelInt q (n + 1) s C f z₀ =
      eulerSqHalf q * TauCeti.qTheta q (q / ∏ i : Fin (n + 1), s i ^ 2) *
        normContourInt (fun zN ↦ thetaPm q (zN ^ 2) /
          thetaBipm q (∏ i : Fin (n + 1), s i) z₀ zN * f zN) (C (Fin.last n)) := by
  let si : Fin (n + 1) → ℂ := fun i ↦ (s i)⁻¹
  have hsi : ∀ i, si i ≠ 0 := fun i ↦ inv_ne_zero (hs i)
  have hθtaili : ∀ i, TauCeti.qTheta q ((tailProd si i)⁻¹ ^ 2) ≠ 0 := fun i ↦ by
    simpa [si, tailProd_inv] using hθtail i
  have hθsi : ∀ i, TauCeti.qTheta q ((si i)⁻¹ ^ 2) ≠ 0 := fun i ↦ by
    simpa [si] using hθs i
  have hadmi : ∀ (k : Fin n),
      let zSet : Set ℂ := if k.val = 0 then {z₀} else
        (C ⟨k.val - 1, by omega⟩).trace
      ∀ zL ∈ zSet, ∀ x ∈ (C (Fin.last n)).trace,
        let a := ![(si k.castSucc)⁻¹ * zL, (si k.castSucc)⁻¹ * zL⁻¹,
          (tailProd si k.succ)⁻¹ * x, (tailProd si k.succ)⁻¹ * x⁻¹]
        (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m) ∧
        (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m) ∧
        IsPositivePoleCycle q a (C k.castSucc) := fun k zL hzL x hx ↦ by
    simpa [si, tailProd_inv] using hadm k zL hzL x hx
  have hcoll := iterMOp_eq_mOp_prod hq0 hq1 n si C f z₀ hsi hθtaili hθsi hz₀ hz_tr hx_tr hf hadmi
  rw [← iterMOp_inv_eq_euler_pow_mul_iterKernelInt q (n + 1) s C f z₀]
  change iterMOp q (n + 1) si C f z₀ = _
  rw [hcoll, mOp_def]
  have hprod_inv : (∏ i : Fin (n + 1), si i)⁻¹ = ∏ i : Fin (n + 1), s i := by
    simp [si, Finset.prod_inv_distrib]
  have hprod_sq : (∏ i : Fin (n + 1), s i) ^ 2 = ∏ i : Fin (n + 1), s i ^ 2 :=
    (Finset.prod_pow (Finset.univ : Finset (Fin (n + 1))) 2 s).symm
  have hprod_ne : (∏ i : Fin (n + 1), s i ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (hs i)
  rw [hprod_inv, hprod_sq, ← TauCeti.qTheta_div_self hq1 hq0 hprod_ne]
  ring

end IteratedMOp

/-! ### Repaired quiver integral Eq. (3) `\eqref{N-integral}` (`main.tex:131–145`) -/

section QuiverIntegral

/-- Nested $(N - 1)$-fold quiver elliptic genus integral matching the repaired left-hand side of
`\eqref{N-integral}` (`main.tex:133–138`) for `N = n + 1`. -/
noncomputable def quiverIntegral (q : ℂ) : (n : ℕ) → (Fin (n + 1) → ℂ) →
    (Fin n → TauCeti.Contour.Cycle) → ℂ → ℂ → ℂ
  | 0, s, _, z₀, zN =>
    TauCeti.qTheta q (s 0 ^ 2) / thetaBipm q (s 0) z₀ zN
  | n + 1, s, C, z₀, zN =>
    TauCeti.qTheta q (s 0 ^ 2) * eulerSqHalf q * normContourInt (fun z₁ ↦
      thetaPm q (z₁ ^ 2) / thetaBipm q (s 0) z₀ z₁ *
        quiverIntegral q n (fun i ↦ s i.succ) (fun i ↦ C i.succ) z₁ zN) (C 0)

/-- Base case evaluation of `quiverIntegral` at `0`. -/
@[simp]
theorem quiverIntegral_zero (q : ℂ) (s : Fin 1 → ℂ) (C : Fin 0 → TauCeti.Contour.Cycle)
    (z₀ zN : ℂ) :
    quiverIntegral q 0 s C z₀ zN =
      TauCeti.qTheta q (s 0 ^ 2) / thetaBipm q (s 0) z₀ zN := by
  rfl

/-- Step evaluation of `quiverIntegral` at `n + 1`. -/
theorem quiverIntegral_succ (q : ℂ) (n : ℕ) (s : Fin (n + 2) → ℂ)
    (C : Fin (n + 1) → TauCeti.Contour.Cycle) (z₀ zN : ℂ) :
    quiverIntegral q (n + 1) s C z₀ zN =
      TauCeti.qTheta q (s 0 ^ 2) * eulerSqHalf q * normContourInt (fun z₁ ↦
        thetaPm q (z₁ ^ 2) / thetaBipm q (s 0) z₀ z₁ *
          quiverIntegral q n (fun i ↦ s i.succ) (fun i ↦ C i.succ) z₁ zN) (C 0) := by
  rfl

/-- Exact identification of `quiverIntegral` with `iterMOp` acting on the terminal flavor kernel
(`main.tex:143–145`). -/
theorem quiverIntegral_eq_iterMOp (q : ℂ) :
    ∀ (n : ℕ) (s : Fin (n + 1) → ℂ) (C : Fin n → TauCeti.Contour.Cycle) (z₀ zN : ℂ),
      quiverIntegral q n s C z₀ zN =
        iterMOp q n (fun i ↦ (s i.castSucc)⁻¹) C
          (fun w ↦ TauCeti.qTheta q (s (Fin.last n) ^ 2) /
            thetaBipm q (s (Fin.last n)) w zN) z₀ := by
  intro n
  induction n with
  | zero =>
    intro s C z₀ zN
    simp [quiverIntegral, iterMOp]
  | succ n ih =>
    intro s C z₀ zN
    rw [quiverIntegral, iterMOp, mOp_def, inv_inv, Fin.castSucc_zero]
    congr 1
    refine normContourInt_congr fun z₁ _ ↦ ?_
    rw [ih (fun i ↦ s i.succ) (fun i ↦ C i.succ) z₁ zN]
    congr 1

/-- Repaired Eq. (3) (`\eqref{N-integral}`, `main.tex:131–141`): replaces the erroneous
`(q;q)_∞^{2N}/2^N` prefactor by `(q;q)_∞^{2(N-1)}/2^{N-1}` (captured by the `N - 1 = n` contour
integrals in `quiverIntegral`) and `∏ s_N^2` by `∏ s_i^2`. -/
theorem quiver_N_integral_repaired {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ∀ (n : ℕ) (s : Fin (n + 1) → ℂ) (C : Fin n → TauCeti.Contour.Cycle) (z₀ zN : ℂ),
      (∀ i, s i ≠ 0) → z₀ ≠ 0 → zN ≠ 0 →
      (∀ i : Fin n, ∀ z ∈ (C i).trace, z ≠ 0) →
      (∀ (k : Fin n),
        let zSet : Set ℂ := if k.val = 0 then {z₀} else
          (C ⟨k.val - 1, by omega⟩).trace
        ∀ zL ∈ zSet,
          let a := ![s k.castSucc * zL, s k.castSucc * zL⁻¹,
            tailProd s k.succ * zN, tailProd s k.succ * zN⁻¹]
          (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m) ∧
          (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m) ∧
          IsPositivePoleCycle q a (C k)) →
      quiverIntegral q n s C z₀ zN =
        TauCeti.qTheta q (q / ∏ i : Fin (n + 1), s i ^ 2) /
          thetaBipm q (∏ i : Fin (n + 1), s i) z₀ zN := by
  intro n
  induction n with
  | zero =>
    intro s C z₀ zN hs _ _ _ _
    simp only [quiverIntegral]
    rw [Fin.prod_univ_one, Fin.prod_univ_one,
      TauCeti.qTheta_div_self hq1 hq0 (pow_ne_zero 2 (hs 0))]
  | succ n ih =>
    intro s C z₀ zN hs hz₀ hzN hz_tr hadm
    let s' : Fin (n + 1) → ℂ := fun i ↦ s i.succ
    let C' : Fin n → TauCeti.Contour.Cycle := fun i ↦ C i.succ
    have hs' : ∀ i, s' i ≠ 0 := fun i ↦ hs i.succ
    have hz_tr' : ∀ i : Fin n, ∀ z ∈ (C' i).trace, z ≠ 0 := fun i z hz ↦ hz_tr i.succ z hz
    have hinner : Set.EqOn
        (fun z₁ ↦ quiverIntegral q n s' C' z₁ zN)
        (fun z₁ ↦ TauCeti.qTheta q (q / ∏ i : Fin (n + 1), s' i ^ 2) /
          thetaBipm q (∏ i : Fin (n + 1), s' i) z₁ zN) (C 0).trace := by
      intro z₁ hz₁
      have hz₁0 : z₁ ≠ 0 := hz_tr 0 z₁ hz₁
      have hadm' : ∀ (k : Fin n),
          let zSet' : Set ℂ := if k.val = 0 then {z₁} else
            (C' ⟨k.val - 1, by omega⟩).trace
          ∀ zL ∈ zSet',
            let a := ![s' k.castSucc * zL, s' k.castSucc * zL⁻¹,
              tailProd s' k.succ * zN, tailProd s' k.succ * zN⁻¹]
            (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m) ∧
            (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m) ∧
            IsPositivePoleCycle q a (C' k) := by
        intro k zSet' zL hzL
        have hstep := hadm k.succ
        have hzL_mem : zL ∈ if k.succ.val = 0 then {z₀} else
            (C ⟨k.succ.val - 1, by omega⟩).trace := by
          dsimp only [zSet'] at hzL
          split_ifs with hk0
          · exact absurd hk0 (Nat.succ_ne_zero k.val)
          · split_ifs at hzL with hkval
            · rw [Set.mem_singleton_iff] at hzL
              subst hzL
              simpa [hkval] using hz₁
            · have hidx : (⟨k.succ.val - 1, by omega⟩ : Fin (n + 1)) =
                  (⟨k.val - 1, by omega⟩ : Fin n).succ := by
                ext; simp; omega
              rw [hidx]
              exact hzL
        simpa [s', C', tailProd_succ] using hstep zL hzL_mem
      exact ih s' C' z₁ zN hs' hz₁0 hzN hz_tr' hadm'
    let P' : ℂ := ∏ i : Fin (n + 1), s' i
    have hP'_eq : P' = tailProd s (Fin.succ 0) := by
      dsimp only [P']
      rw [← tailProd_zero s' (Nat.succ_pos n), tailProd_succ]
      rfl
    have hP'_ne : P' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs' i
    have hP'_sq : (∏ i : Fin (n + 1), s' i ^ 2) = P' ^ 2 :=
      Finset.prod_pow (Finset.univ : Finset (Fin (n + 1))) 2 s'
    have hdiv_refl : TauCeti.qTheta q (q / ∏ i : Fin (n + 1), s' i ^ 2) =
        TauCeti.qTheta q (P' ^ 2) := by
      rw [hP'_sq, TauCeti.qTheta_div_self hq1 hq0 (pow_ne_zero 2 hP'_ne)]
    let a : Fin 4 → ℂ := ![s 0 * z₀, s 0 * z₀⁻¹, P' * zN, P' * zN⁻¹]
    have ha0 : ∀ i : Fin 4, a i ≠ 0 := forall_fin4
      (mul_ne_zero (hs 0) hz₀) (mul_ne_zero (hs 0) (inv_ne_zero hz₀))
      (mul_ne_zero hP'_ne hzN) (mul_ne_zero hP'_ne (inv_ne_zero hzN))
    have hadm0 := hadm 0 z₀ (by simp)
    have hsep0 : ∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m := by
      simpa [a, hP'_eq] using hadm0.1
    have hprod0 : ∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m := by
      simpa [a, hP'_eq] using hadm0.2.1
    have hC0 : IsPositivePoleCycle q a (C 0) := by
      simpa [a, hP'_eq] using hadm0.2.2
    have hdec := decoration_equation hq0 hq1 ha0 hsep0 hprod0 hC0
    have h01 : a 0 * a 1 = s 0 ^ 2 := by
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hz₀]
    have h23 : a 2 * a 3 = P' ^ 2 := by
      simp only [a, Matrix.cons_val]; field_simp [hzN]
    have hθs0 : TauCeti.qTheta q (s 0 ^ 2) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod0 0 1 (by decide) k (by simpa [h01] using hk)
    have hθP' : TauCeti.qTheta q (P' ^ 2) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hprod0 2 3 (by decide) k (by simpa [h23] using hk)
    have hprod4 : (∏ i : Fin 4, a i) = ∏ i : Fin (n + 2), s i ^ 2 := by
      rw [Fin.prod_univ_four, Fin.prod_univ_succ]
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change (s 0 * z₀) * (s 0 * z₀⁻¹) * (P' * zN) * (P' * zN⁻¹) = _
      have hsqP : P' * P' = ∏ i : Fin (n + 1), s i.succ ^ 2 := by
        rw [← sq, ← hP'_sq]
      field_simp [hz₀, hzN]
      rw [← hsqP]
      ring
    have hmid : TauCeti.qTheta q (a 0 * a 2) * TauCeti.qTheta q (a 0 * a 3) *
        TauCeti.qTheta q (a 1 * a 2) * TauCeti.qTheta q (a 1 * a 3) =
        thetaBipm q (∏ i : Fin (n + 2), s i) z₀ zN := by
      rw [thetaBipm_eq_prod, Fin.prod_univ_succ]
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change TauCeti.qTheta q (s 0 * z₀ * (P' * zN)) *
          TauCeti.qTheta q (s 0 * z₀ * (P' * zN⁻¹)) *
          TauCeti.qTheta q (s 0 * z₀⁻¹ * (P' * zN)) *
          TauCeti.qTheta q (s 0 * z₀⁻¹ * (P' * zN⁻¹)) =
        TauCeti.qTheta q (s 0 * P' * z₀ * zN) * TauCeti.qTheta q (s 0 * P' * z₀ * zN⁻¹) *
          TauCeti.qTheta q (s 0 * P' * z₀⁻¹ * zN) * TauCeti.qTheta q (s 0 * P' * z₀⁻¹ * zN⁻¹)
      ring_nf
    have hcongr : normContourInt (fun z₁ ↦
        thetaPm q (z₁ ^ 2) / thetaBipm q (s 0) z₀ z₁ *
          quiverIntegral q n s' C' z₁ zN) (C 0) =
        TauCeti.qTheta q (P' ^ 2) * normContourInt (seedIntegrand q a) (C 0) := by
      rw [← normContourInt_const_mul]
      refine normContourInt_congr fun z₁ hz₁ ↦ ?_
      have hzi : quiverIntegral q n s' C' z₁ zN =
          TauCeti.qTheta q (q / ∏ i : Fin (n + 1), s' i ^ 2) /
            thetaBipm q (∏ i : Fin (n + 1), s' i) z₁ zN := hinner hz₁
      rw [hzi, hdiv_refl, seedIntegrand_def, show (∏ i : Fin 4, thetaShiftPm q (a i) z₁) =
        thetaBipm q (s 0) z₀ z₁ * thetaBipm q P' z₁ zN by
        rw [Fin.prod_univ_four]
        simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [thetaBipm_def, thetaBipm_comm q P' z₁ zN, thetaBipm_def]
        ring]
      ring
    rw [quiverIntegral]
    change TauCeti.qTheta q (s 0 ^ 2) * eulerSqHalf q *
        normContourInt (fun z₁ ↦ thetaPm q (z₁ ^ 2) / thetaBipm q (s 0) z₀ z₁ *
          quiverIntegral q n s' C' z₁ zN) (C 0) = _
    rw [hcongr, show TauCeti.qTheta q (s 0 ^ 2) * eulerSqHalf q *
        (TauCeti.qTheta q (P' ^ 2) * normContourInt (seedIntegrand q a) (C 0)) =
        TauCeti.qTheta q (s 0 ^ 2) * TauCeti.qTheta q (P' ^ 2) *
          (eulerSqHalf q * normContourInt (seedIntegrand q a) (C 0)) by ring,
      hdec, h01, h23, hprod4, show TauCeti.qTheta q (s 0 ^ 2) * TauCeti.qTheta q (a 0 * a 2) *
        TauCeti.qTheta q (a 0 * a 3) * TauCeti.qTheta q (a 1 * a 2) *
        TauCeti.qTheta q (a 1 * a 3) * TauCeti.qTheta q (P' ^ 2) =
        TauCeti.qTheta q (s 0 ^ 2) * TauCeti.qTheta q (P' ^ 2) *
          thetaBipm q (∏ i : Fin (n + 2), s i) z₀ zN by rw [← hmid]; ring]
    field_simp [hθs0, hθP']

/-- Joint non-vacuity witness for `quiver_N_integral_repaired` at `N = 2` (`n = 1`) on
`q = 1 / 100`, `s = ![1 / 2, 1 / 3]`, `C = ![annulusCycle (1 / 5) (4 / 5)]`, `z₀ = I`, and
`zN = 4 / 5`. -/
theorem quiver_N2_annulus_witness :
    let q : ℂ := 1 / 100
    let s : Fin 2 → ℂ := ![1 / 2, 1 / 3]
    let C : Fin 1 → TauCeti.Contour.Cycle := ![annulusCycle (1 / 5) (4 / 5)]
    let z₀ : ℂ := Complex.I
    let zN : ℂ := 4 / 5
    q ≠ 0 ∧ ‖q‖ < 1 ∧ (∀ i, s i ≠ 0) ∧ z₀ ≠ 0 ∧ zN ≠ 0 ∧
      (∀ i : Fin 1, ∀ z ∈ (C i).trace, z ≠ 0) ∧
      (∀ (k : Fin 1),
        let zSet : Set ℂ := if k.val = 0 then {z₀} else
          (C ⟨k.val - 1, by omega⟩).trace
        ∀ zL ∈ zSet,
          let a := ![s k.castSucc * zL, s k.castSucc * zL⁻¹,
            tailProd s k.succ * zN, tailProd s k.succ * zN⁻¹]
          (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m) ∧
          (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m) ∧
          IsPositivePoleCycle q a (C k)) ∧
      quiverIntegral q 1 s C z₀ zN =
        TauCeti.qTheta q (q / ∏ i : Fin 2, s i ^ 2) /
          thetaBipm q (∏ i : Fin 2, s i) z₀ zN := by
  intro q s C z₀ zN
  have hq0 : q ≠ 0 := by norm_num [q]
  have hqn : ‖q‖ = 1 / 100 := by norm_num [q]
  have hqpos : 0 < ‖q‖ := by rw [hqn]; norm_num
  have hq1 : ‖q‖ < 1 := by rw [hqn]; norm_num
  have hs : ∀ i : Fin 2, s i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [s]
  have hz₀ : z₀ ≠ 0 := Complex.I_ne_zero
  have hzN : zN ≠ 0 := by norm_num [zN]
  have hz_tr : ∀ i : Fin 1, ∀ z ∈ (C i).trace, z ≠ 0 := by
    intro i z hz
    rw [Fin.eq_zero i] at hz
    simp only [C, Matrix.cons_val_zero, annulusCycle_def, sub_eq_add_neg] at hz
    rcases TauCeti.Contour.Cycle.trace_add_subset _ _ hz with h2 | h1
    · rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5),
        Metric.mem_sphere, dist_zero_right] at h2
      exact norm_pos_iff.mp (by rw [h2]; norm_num)
    · rw [TauCeti.Contour.Cycle.trace_neg, TauCeti.Contour.Cycle.trace_circleCycle,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), Metric.mem_sphere, dist_zero_right] at h1
      exact norm_pos_iff.mp (by rw [h1]; norm_num)
  have htail : tailProd s (Fin.succ 0) = 1 / 3 := by
    dsimp only [tailProd]
    rw [Fin.prod_univ_two]
    simp [s]
  have hadm : ∀ (k : Fin 1),
      let zSet : Set ℂ := if k.val = 0 then {z₀} else
        (C ⟨k.val - 1, by omega⟩).trace
      ∀ zL ∈ zSet,
        let a := ![s k.castSucc * zL, s k.castSucc * zL⁻¹,
          tailProd s k.succ * zN, tailProd s k.succ * zN⁻¹]
        (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i ≠ a j * q ^ m) ∧
        (∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, a i * a j ≠ q ^ m) ∧
        IsPositivePoleCycle q a (C k) := by
    intro k
    obtain rfl : k = 0 := Fin.eq_zero k
    intro zSet zL hzL a
    dsimp only [zSet] at hzL
    simp only [Fin.val_zero, ↓reduceIte, Set.mem_singleton_iff] at hzL
    subst hzL
    have h0 : ‖a 0‖ = 1 / 2 := by
      change ‖(1 / 2 : ℂ) * Complex.I‖ = 1 / 2
      norm_num
    have h1 : ‖a 1‖ = 1 / 2 := by
      change ‖(1 / 2 : ℂ) * Complex.I⁻¹‖ = 1 / 2
      norm_num
    have h2 : ‖a 2‖ = 4 / 15 := by
      dsimp only [a, zN]
      rw [htail]
      change ‖(1 / 3 : ℂ) * (4 / 5)‖ = 4 / 15
      norm_num
    have h3 : ‖a 3‖ = 5 / 12 := by
      dsimp only [a, zN]
      rw [htail]
      change ‖(1 / 3 : ℂ) * (4 / 5 : ℂ)⁻¹‖ = 5 / 12
      norm_num
    have ha0 : ∀ r : Fin 4, a r ≠ 0 := forall_fin4
      (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith))
      (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith))
    have hratio : ∀ {i j : Fin 4} {m : ℤ}, a i = a j * q ^ m → a i * (a j)⁻¹ = q ^ m :=
      fun hm ↦ by rw [hm]; field_simp [ha0 _]
    have hm01 : a 0 * (a 1)⁻¹ = -1 := by
      change ((1 / 2 : ℂ) * Complex.I) * ((1 / 2 : ℂ) * Complex.I⁻¹)⁻¹ = -1
      rw [mul_inv, inv_inv]
      calc ((1 / 2 : ℂ) * Complex.I) * ((1 / 2 : ℂ)⁻¹ * Complex.I)
          = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
    have hm10 : a 1 * (a 0)⁻¹ = -1 := by
      change ((1 / 2 : ℂ) * Complex.I⁻¹) * ((1 / 2 : ℂ) * Complex.I)⁻¹ = -1
      rw [mul_inv]
      calc ((1 / 2 : ℂ) * Complex.I⁻¹) * ((1 / 2 : ℂ)⁻¹ * Complex.I⁻¹)
          = (Complex.I * Complex.I)⁻¹ := by ring_nf
        _ = -1 := by rw [Complex.I_mul_I, inv_neg, inv_one]
    refine ⟨?_, ?_, ?_⟩
    · refine forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
        (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
      · exact fun h ↦ absurd rfl h
      · exact fun _ m hm ↦ neg_one_ne_zpow_of_norm_lt_one' hqpos hq1 m (hm01 ▸ hratio hm)
      · exact fun _ m hm ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inr (by
          rw [norm_mul, norm_inv, h0, h2, hqn]; constructor <;> norm_num)) m (hratio hm)
      · exact fun _ m hm ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inr (by
          rw [norm_mul, norm_inv, h0, h3, hqn]; constructor <;> norm_num)) m (hratio hm)
      · exact fun _ m hm ↦ neg_one_ne_zpow_of_norm_lt_one' hqpos hq1 m (hm10 ▸ hratio hm)
      · exact fun h ↦ absurd rfl h
      · exact fun _ m hm ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inr (by
          rw [norm_mul, norm_inv, h1, h2, hqn]; constructor <;> norm_num)) m (hratio hm)
      · exact fun _ m hm ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inr (by
          rw [norm_mul, norm_inv, h1, h3, hqn]; constructor <;> norm_num)) m (hratio hm)
      · exact fun _ m hm ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, norm_inv, h2, h0, hqn]; constructor <;> norm_num)) m (hratio hm)
      · exact fun _ m hm ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, norm_inv, h2, h1, hqn]; constructor <;> norm_num)) m (hratio hm)
      · exact fun h ↦ absurd rfl h
      · exact fun _ m hm ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, norm_inv, h2, h3, hqn]; constructor <;> norm_num)) m (hratio hm)
      · exact fun _ m hm ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, norm_inv, h3, h0, hqn]; constructor <;> norm_num)) m (hratio hm)
      · exact fun _ m hm ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, norm_inv, h3, h1, hqn]; constructor <;> norm_num)) m (hratio hm)
      · exact fun _ m hm ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inr (by
          rw [norm_mul, norm_inv, h3, h2, hqn]; constructor <;> norm_num)) m (hratio hm)
      · exact fun h ↦ absurd rfl h
    · refine forall_fin4 (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
        (forall_fin4 ?_ ?_ ?_ ?_) (forall_fin4 ?_ ?_ ?_ ?_)
      · exact fun h ↦ absurd rfl h
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h0, h1, hqn]; constructor <;> norm_num)) m
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h0, h2, hqn]; constructor <;> norm_num)) m
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h0, h3, hqn]; constructor <;> norm_num)) m
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h1, h0, hqn]; constructor <;> norm_num)) m
      · exact fun h ↦ absurd rfl h
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h1, h2, hqn]; constructor <;> norm_num)) m
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h1, h3, hqn]; constructor <;> norm_num)) m
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h2, h0, hqn]; constructor <;> norm_num)) m
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h2, h1, hqn]; constructor <;> norm_num)) m
      · exact fun h ↦ absurd rfl h
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h2, h3, hqn]; constructor <;> norm_num)) m
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h3, h0, hqn]; constructor <;> norm_num)) m
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h3, h1, hqn]; constructor <;> norm_num)) m
      · exact fun _ m ↦ ne_zpow_of_norm_mem_Ioo' hqpos hq1 (Or.inl (by
          rw [norm_mul, h3, h2, hqn]; constructor <;> norm_num)) m
      · exact fun h ↦ absurd rfl h
    · simpa [C] using isPositivePoleCycle_annulus hqpos hq1
        (by norm_num) (by norm_num) (by norm_num)
        (forall_fin4 (by linarith) (by linarith) (by linarith) (by linarith))
        (forall_fin4 (by linarith) (by linarith) (by linarith) (by linarith))
        (forall_fin4 (by rw [hqn]; linarith) (by rw [hqn]; linarith)
          (by rw [hqn]; linarith) (by rw [hqn]; linarith))
  exact ⟨hq0, hq1, hs, hz₀, hzN, hz_tr, hadm,
    quiver_N_integral_repaired hq0 hq1 1 s C z₀ zN hs hz₀ hzN hz_tr hadm⟩

end QuiverIntegral

end Papers.arxiv_2510_19713

end
