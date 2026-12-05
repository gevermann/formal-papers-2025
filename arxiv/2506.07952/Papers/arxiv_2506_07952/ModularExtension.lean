module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07952.ContinuousExtensionProps
public import Papers.arxiv_2506_07952.ModularityAndDR

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Modular Extensions, $\Gamma_0$ Regularity, and Variational Equivalence (`arXiv:2506.07952`)

Formalization of the matrix characterization of normalized modular lattice functions
(`lem:modularFct`), the linear continuous-extension characterization (`prop: modular-extension`),
$\Gamma_0(\mathbb{R}^{n \times m})$ regularity of `bachExt` for normalized submodular functions
(`DSMinIntegerLattice.tex:152`), continuous-DC equivalence (`eq:dsminCont`), and equivalence
between the DCA linear-tilted submodular subproblem and discrete submodular minimization
(`DSMinIntegerLattice.tex:224-228`) from George Orfanides, Tim Hoheisel, and Marwa El Halabi,
*Discrete and Continuous Difference of Submodular Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **Normalized modular representation (`lem:modularFct`)**:
  `Papers.arxiv_2506_07952.modularMatrixFun`,
  `Papers.arxiv_2506_07952.modularMatrixFun_eq_frobeniusPairing`,
  `Papers.arxiv_2506_07952.isModularOn_univ_modularMatrixFun`,
  `Papers.arxiv_2506_07952.lem_modularFct`.
- **Modular continuous extension (`prop: modular-extension`)**:
  `Papers.arxiv_2506_07952.bachSubgrad_modularMatrixFun`,
  `Papers.arxiv_2506_07952.bachExtReal_modularMatrixFun`,
  `Papers.arxiv_2506_07952.prop_modular_extension`,
  `Papers.arxiv_2506_07952.prop_modular_extension_exists`,
  `Papers.arxiv_2506_07952.not_modular_zero_of_unnormalized`.
- **$\Gamma_0$ regularity, DC equivalence & DCA subproblem**:
  `Papers.arxiv_2506_07952.isSubmodularOn_sub_isModularOn`,
  `Papers.arxiv_2506_07952.bachExt_inGamma0_of_isSubmodularOn`,
  `Papers.arxiv_2506_07952.bachExt_add_charIndicator_inGamma0`,
  `Papers.arxiv_2506_07952.dcProgram_equiv_dsMin`,
  `Papers.arxiv_2506_07952.subproblem_equiv_submod`,
  `Papers.arxiv_2506_07952.subproblem_eps_min_to_discrete`.

## Source correspondence

- `appendix-proofs.tex` and `DSMinIntegerLattice.tex` (lines 148–152, 190–191,
  224–228): all declarations.

## Formalization Notes

None (the normalization hypothesis `F 0 = 0` stated in prose at `prop: modular-extension` is kept
explicit in the converse direction since `bachExtReal` ignores additive constants).
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section ModularMatrixForm

/-- Normalized modular lattice function associated to `W : Matrix (Fin n) (Fin m) ℝ`:
`modularMatrixFun W x = ∑ i, ∑ j < x i, W i j`. -/
def modularMatrixFun {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → Fin (m + 1)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, if (j : ℕ) < (x i : ℕ) then W i j else 0

theorem modularMatrixFun_def {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → Fin (m + 1)) :
    modularMatrixFun W x =
      ∑ i : Fin n, ∑ j : Fin m, if (j : ℕ) < (x i : ℕ) then W i j else 0 := rfl

@[simp]
theorem modularMatrixFun_zero {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    modularMatrixFun W 0 = 0 := by
  simp [modularMatrixFun_def]

/-- Pairing form: `modularMatrixFun W x = frobeniusPairing n m (thetaInv x) W`. -/
theorem modularMatrixFun_eq_frobeniusPairing {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → Fin (m + 1)) :
    modularMatrixFun W x = frobeniusPairing n m (thetaInv x) W := by
  simp only [modularMatrixFun_def, frobeniusPairing_apply, thetaInv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Every `modularMatrixFun W` is modular on `Fin n → Fin (m + 1)`. -/
theorem isModularOn_univ_modularMatrixFun {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    IsModularOn Set.univ (modularMatrixFun W) := by
  rw [isModularOn_iff]
  intro x _ y _
  simp only [modularMatrixFun_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (x i) (y i) with hxy | hyx
  · simp [Pi.sup_apply, Pi.inf_apply, max_eq_right hxy, min_eq_left hxy, add_comm]
  · simp [Pi.sup_apply, Pi.inf_apply, max_eq_left hyx, min_eq_right hyx]

private noncomputable def realToFin {m : ℕ} (t : ℝ) : Fin (m + 1) :=
  ⟨min m (Nat.floor (max t 0)), Nat.lt_succ_of_le (min_le_left _ _)⟩

private lemma realToFin_coe {m : ℕ} (k : Fin (m + 1)) : realToFin (m := m) (k : ℝ) = k := by
  ext
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.1
  have hmax : max (k : ℝ) 0 = (k : ℝ) := max_eq_left hk_nonneg
  have hfl : Nat.floor (max (k : ℝ) 0) = k.1 := by rw [hmax]; exact Nat.floor_natCast k.1
  change min m (Nat.floor (max (k : ℝ) 0)) = k.1
  rw [hfl]
  exact min_eq_right (Nat.le_of_lt_succ k.isLt)

private lemma realToFin_monotone {m : ℕ} : Monotone (realToFin (m := m)) := by
  intro a b hab
  change min m (Nat.floor (max a 0)) ≤ min m (Nat.floor (max b 0))
  exact min_le_min_left m (Nat.floor_mono (max_le_max hab le_rfl))

/-- **Modular representation lemma (`lem:modularFct`)**: `F : [0:m]^n → ℝ` is normalized and
modular iff there exists `W : Matrix (Fin n) (Fin m) ℝ` with `F = modularMatrixFun W`. -/
theorem lem_modularFct {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) :
    (IsModularOn Set.univ F ∧ F 0 = 0) ↔
      ∃ W : Matrix (Fin n) (Fin m) ℝ, ∀ x, F x = modularMatrixFun W x := by
  constructor
  · rintro ⟨hFmod, hF0⟩
    let X : Fin n → Set ℝ := fun _ ↦ Set.range (fun k : Fin (m + 1) ↦ (k : ℝ))
    have hX_ne : ∀ i : Fin n, (X i).Nonempty := fun _ ↦ ⟨0, 0, by simp⟩
    let F_real : (Fin n → ℝ) → ℝ := fun u ↦ F (fun i ↦ realToFin (u i))
    have hF_real_mod : IsModularOn (Set.univ.pi X) F_real := by
      rw [isModularOn_iff]
      intro u _ v _
      have hsup : (fun i ↦ realToFin (m := m) ((u ⊔ v) i)) =
          (fun i ↦ realToFin (m := m) (u i)) ⊔ (fun i ↦ realToFin (m := m) (v i)) :=
        funext fun i ↦ (realToFin_monotone (m := m)).map_max
      have hinf : (fun i ↦ realToFin (m := m) ((u ⊓ v) i)) =
          (fun i ↦ realToFin (m := m) (u i)) ⊓ (fun i ↦ realToFin (m := m) (v i)) :=
        funext fun i ↦ (realToFin_monotone (m := m)).map_min
      dsimp only [F_real]
      rw [hsup, hinf]
      exact (isModularOn_iff _ _).1 hFmod _ (Set.mem_univ _) _ (Set.mem_univ _)
    have hF_real_0 : F_real 0 = 0 := by
      dsimp only [F_real]
      have hz : (fun i : Fin n ↦ realToFin (m := m) 0) = 0 :=
        funext fun _ ↦ by simpa using realToFin_coe (0 : Fin (m + 1))
      simpa only [Pi.zero_apply, hz] using hF0
    have hF_real_norm : IsNormalizedOn (Set.univ.pi X) F_real := by
      refine (isNormalizedOn_iff _ _).2 ⟨0, fun _ _ ↦ ⟨0, by simp⟩, fun u hu i ↦ ?_, hF_real_0⟩
      obtain ⟨k, hk⟩ := hu i (Set.mem_univ i)
      rw [← hk]
      exact Nat.cast_nonneg k.1
    obtain ⟨φ, hφ⟩ :=
      (isModularOn_pi_iff_separable_of_isNormalizedOn hX_ne hF_real_norm).1 hF_real_mod
    let W : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun i j ↦ φ i ((j.succ : Fin (m + 1)) : ℝ) - φ i ((j.castSucc : Fin (m + 1)) : ℝ)
    refine ⟨W, fun x ↦ ?_⟩
    have hx_mem : (fun i ↦ ((x i : ℕ) : ℝ)) ∈ Set.univ.pi X := fun i _ ↦ ⟨x i, rfl⟩
    have h0_mem : (0 : Fin n → ℝ) ∈ Set.univ.pi X := fun _ _ ↦ ⟨0, by simp⟩
    have hx_eq : F x = ∑ i : Fin n, φ i ((x i : ℕ) : ℝ) := by
      have h1 := hφ _ hx_mem
      have hreal : F_real (fun i ↦ ((x i : ℕ) : ℝ)) = F x := by
        dsimp only [F_real]
        congr 1; funext i; exact realToFin_coe (x i)
      rwa [hreal] at h1
    have h0_eq : (0 : ℝ) = ∑ i : Fin n, φ i 0 := by
      simpa only [hF_real_0, Pi.zero_apply] using hφ 0 h0_mem
    rw [hx_eq]
    calc ∑ i : Fin n, φ i ((x i : ℕ) : ℝ)
        = (∑ i : Fin n, φ i ((x i : ℕ) : ℝ)) - ∑ i : Fin n, φ i 0 := by rw [← h0_eq, sub_zero]
      _ = ∑ i : Fin n, (φ i ((x i : ℕ) : ℝ) - φ i 0) := by rw [Finset.sum_sub_distrib]
      _ = modularMatrixFun W x := by
        rw [modularMatrixFun_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have htake := sum_fin_sub_take (fun r : Fin (m + 1) ↦ φ i (r : ℝ))
          (Nat.le_of_lt_succ (x i).isLt)
        simp only [Fin.val_zero, Nat.cast_zero, Matrix.of_apply, W] at htake ⊢
        exact htake.symm
  · rintro ⟨W, hEq⟩
    have hfn : F = modularMatrixFun W := funext hEq
    rw [hfn]
    exact ⟨isModularOn_univ_modularMatrixFun W, modularMatrixFun_zero W⟩

end ModularMatrixForm

section ModularContinuousExtension

/-- For any row-stable permutation `σ`, `bachSubgrad (modularMatrixFun W) σ = W`. -/
theorem bachSubgrad_modularMatrixFun {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    {σ : Equiv.Perm (Fin (n * m))} (hσ : IsRowStablePerm σ) :
    bachSubgrad (modularMatrixFun W) σ = W := by
  ext i j
  rw [bachSubgrad_def]
  set r := σ.symm (finProdFinEquiv (i, j))
  have hr_idx : matIdx (σ r) = (i, j) := by simp [r]
  have hrow : (matIdx (σ r)).1 = i := congrArg Prod.fst hr_idx
  have hcol : (matIdx (σ r)).2 = j := congrArg Prod.snd hr_idx
  have hch_cast : (chainVec σ r.castSucc i : ℕ) = (j : ℕ) := by
    rw [← hrow, ← hcol]
    exact chainVec_castSucc_rowStable hσ r
  have hch_succ : (chainVec σ r.succ i : ℕ) = (j : ℕ) + 1 := by
    simp [chainVec_succ_val, hrow, hch_cast]
  have hother : ∀ i' : Fin n, i' ≠ i →
      (chainVec σ r.succ i' : ℕ) = (chainVec σ r.castSucc i' : ℕ) := fun i' hi' ↦ by
    simp [chainVec_succ_val, hrow, hi']
  simp only [modularMatrixFun_def, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [hch_succ, hch_cast]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have hne : (j' : ℕ) ≠ (j : ℕ) := fun h ↦ hj' (Fin.ext h)
      have hiff : (j' : ℕ) < (j : ℕ) + 1 ↔ (j' : ℕ) < (j : ℕ) := by omega
      simp [hiff]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    simp only [hother i' hi', sub_self, Finset.sum_const_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- On `ℝ_↓^{n×m}`, the continuous extension of `modularMatrixFun W` equals `⟨W, X⟩_F`. -/
theorem bachExtReal_modularMatrixFun {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : X ∈ rowAntitoneMat n m) :
    bachExtReal (modularMatrixFun W) X = frobeniusPairing n m W X := by
  have h1 := frobeniusPairing_bachSubgrad_eq_bachExtReal (modularMatrixFun W)
    (isNonIncreasingPerm_canonicalPerm X)
  rw [bachSubgrad_modularMatrixFun W (isRowStablePerm_canonicalPerm hX)] at h1
  rw [← h1, frobeniusPairing_symm]

/-- **Linearity characterization of modular extensions (`prop: modular-extension`)**:
for a fixed `W`, `F` is normalized, modular, and given by `modularMatrixFun W` iff `F 0 = 0` and
`bachExtReal F X = ⟨W, X⟩_F` on `ℝ_↓^{n×m}`. -/
theorem prop_modular_extension {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) :
    (IsModularOn Set.univ F ∧ F 0 = 0 ∧ ∀ x, F x = modularMatrixFun W x) ↔
      (F 0 = 0 ∧ ∀ X ∈ rowAntitoneMat n m, bachExtReal F X = frobeniusPairing n m W X) := by
  constructor
  · rintro ⟨_, hF0, hEq⟩
    refine ⟨hF0, fun X hX ↦ ?_⟩
    have hfn : F = modularMatrixFun W := funext hEq
    rw [hfn]
    exact bachExtReal_modularMatrixFun W hX
  · rintro ⟨hF0, hExt⟩
    have hEq : ∀ x, F x = modularMatrixFun W x := fun x ↦ by
      have hmem : thetaInv x ∈ rowAntitoneMat n m :=
        rowAntitoneUnitMat_subset_rowAntitoneMat n m
          (rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat x))
      rw [← bachExtReal_thetaInv hF0 x, hExt _ hmem,
        modularMatrixFun_eq_frobeniusPairing, frobeniusPairing_symm]
    exact ⟨((lem_modularFct F).2 ⟨W, hEq⟩).1, hF0, hEq⟩

/-- Existential form of `prop: modular-extension`. -/
theorem prop_modular_extension_exists {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) :
    (IsModularOn Set.univ F ∧ F 0 = 0) ↔
      (F 0 = 0 ∧ ∃ W : Matrix (Fin n) (Fin m) ℝ,
        ∀ X ∈ rowAntitoneMat n m, bachExtReal F X = frobeniusPairing n m W X) := by
  rw [lem_modularFct F]
  constructor
  · rintro ⟨W, hEq⟩
    have hF0 : F 0 = 0 := by rw [hEq 0, modularMatrixFun_zero]
    exact ⟨hF0, W, fun X hX ↦ ((prop_modular_extension F W).1
      ⟨((lem_modularFct F).2 ⟨W, hEq⟩).1, hF0, hEq⟩).2 X hX⟩
  · rintro ⟨hF0, W, hExt⟩
    exact ⟨W, ((prop_modular_extension F W).2 ⟨hF0, hExt⟩).2.2⟩

/-- Counterexample showing `(hF0 : F 0 = 0)` is necessary in the converse of
`prop: modular-extension`: the constant function `F x = 1` has `bachExtReal F X = ⟨0, X⟩_F`
everywhere, yet `F ≠ modularMatrixFun 0`. -/
theorem not_modular_zero_of_unnormalized {n m : ℕ} :
    let F : (Fin n → Fin (m + 1)) → ℝ := fun _ ↦ 1
    (∀ X : Matrix (Fin n) (Fin m) ℝ, bachExtReal F X = frobeniusPairing n m 0 X) ∧ F 0 ≠ 0 := by
  intro F
  refine ⟨fun X ↦ ?_, by simp [F]⟩
  have h1 : F = fun x ↦ (0 : (Fin n → Fin (m + 1)) → ℝ) x + 1 := funext fun _ ↦ by simp [F]
  rw [h1, bachExtReal_add_const]
  simp [bachExtReal_def]

end ModularContinuousExtension

section VariationalAndSubproblems

/-- Subtracting a modular function preserves submodularity on `S`. -/
theorem isSubmodularOn_sub_isModularOn {α : Type*} [Lattice α] {S : Set α} {G H : α → ℝ}
    (hG : IsSubmodularOn S G) (hH : IsModularOn S H) :
    IsSubmodularOn S (fun x ↦ G x - H x) := by
  have hadd := hG.add hH.isSupermodularOn
  intro x hx y hy
  simpa only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg] using hadd x hx y hy

/-- **Convexity & l.s.c. regularity (`DSMinIntegerLattice.tex:152`)**: for normalized submodular
`F : [0:m]^n → ℝ`, `bachExt F` belongs to `Γ₀(ℝ^{n × m})`. -/
theorem bachExt_inGamma0_of_isSubmodularOn {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ}
    (hF0 : F 0 = 0) (hFsub : IsSubmodularOn Set.univ F) :
    VariationalAnalysis.InGamma0 (bachExt F) := by
  classical
  rw [VariationalAnalysis.inGamma0_iff]
  refine ⟨⟨bachExt_ne_bot F, 0, by simp⟩,
    lowerSemicontinuous_bachExt_of_isSubmodularOn hF0 hFsub, ?_⟩
  have hepi : {p : Matrix (Fin n) (Fin m) ℝ × ℝ | bachExt F p.1 ≤ (p.2 : EReal)} =
      {p : Matrix (Fin n) (Fin m) ℝ × ℝ |
        (if p.1 ∈ rowAntitoneMat n m then (bachExtReal F p.1 : EReal) else ⊤) ≤ (p.2 : EReal)} := by
    ext ⟨X, r⟩
    by_cases hX : X ∈ rowAntitoneMat n m
    · simp only [Set.mem_ofPred_eq, bachExt_of_mem F hX, hX, ↓reduceIte]
    · simp only [Set.mem_ofPred_eq, bachExt_of_notMem F hX, hX, ↓reduceIte]
  rw [hepi]
  exact (TauCeti.convexOn_iff_convex_epigraph_ite
    (Ω := rowAntitoneMat n m) (u := bachExtReal F)).1 ((prop_LE_convex_iff hF0).2 hFsub)

/-- Constrained extension `X ↦ bachExt G X + δ_{[0,1]_↓}(X)` belongs to `Γ₀(ℝ^{n × m})` whenever
`G` is normalized and submodular. -/
theorem bachExt_add_charIndicator_inGamma0 {n m : ℕ} {G : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hGsub : IsSubmodularOn Set.univ G) :
    VariationalAnalysis.InGamma0
      (fun X ↦ bachExt G X + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) X) := by
  have hind : VariationalAnalysis.InGamma0
      (VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m)) :=
    VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨⟨0, zero_mem_rowAntitoneUnitMat n m⟩, isClosed_rowAntitoneUnitMat n m,
        convex_rowAntitoneUnitMat n m⟩
  refine (bachExt_inGamma0_of_isSubmodularOn hG0 hGsub).add_of_exists_ne_top hind ⟨0, ?_, ?_⟩
  · simp
  · simp

/-- **Continuous DC equivalence (`eq:dsminCont`, `DSMinIntegerLattice.tex:148-152, 190-191`)**:
for `F = G - H` with `G, H` normalized submodular, setting
`g = bachExt G + δ_{[0,1]_↓}` and `h = bachExt H` gives `g, h ∈ Γ₀(ℝ^{n×m})`, agreement of
`dcObjective g h` with `bachExtReal F` on `[0,1]_↓^{n×m}` (and `⊤` outside), and equality of
global minima together with minimizer maps `Θ⁻¹` and `roundMatrix`. -/
theorem dcProgram_equiv_dsMin {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hHsub : IsSubmodularOn Set.univ H) (hEq : ∀ x, F x = G x - H x) :
    let g := fun X ↦ bachExt G X + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) X
    let h := bachExt H
    VariationalAnalysis.InGamma0 g ∧ VariationalAnalysis.InGamma0 h ∧
      (∀ X ∈ rowAntitoneUnitMat n m, dcObjective g h X = (bachExtReal F X : EReal) ∧
        (dcObjective g h X).toReal = bachExtReal F X) ∧
      (∀ X ∉ rowAntitoneUnitMat n m, dcObjective g h X = ⊤) ∧
      sInf (Set.range F) =
        sInf ((fun X ↦ (dcObjective g h X).toReal) '' rowAntitoneUnitMat n m) ∧
      (∀ xstar : Fin n → Fin (m + 1), IsMinOn F Set.univ xstar →
        IsMinOn (fun X ↦ (dcObjective g h X).toReal)
          (rowAntitoneUnitMat n m) (thetaInv xstar)) ∧
      (∀ Xstar ∈ rowAntitoneUnitMat n m,
        IsMinOn (fun X ↦ (dcObjective g h X).toReal) (rowAntitoneUnitMat n m) Xstar →
        IsMinOn F Set.univ (roundMatrix F Xstar)) := by
  intro g h
  have hg : VariationalAnalysis.InGamma0 g := bachExt_add_charIndicator_inGamma0 hG0 hGsub
  have hh : VariationalAnalysis.InGamma0 h := bachExt_inGamma0_of_isSubmodularOn hH0 hHsub
  have hF0 : F 0 = 0 := by rw [hEq 0, hG0, hH0, sub_zero]
  have hon : ∀ X ∈ rowAntitoneUnitMat n m, dcObjective g h X = (bachExtReal F X : EReal) ∧
      (dcObjective g h X).toReal = bachExtReal F X := fun X hX ↦ by
    have hX' := rowAntitoneUnitMat_subset_rowAntitoneMat n m hX
    have hgX : g X = (bachExtReal G X : EReal) := by
      simp [g, hX', hX]
    have hhX : h X = (bachExtReal H X : EReal) := by
      simp [h, hX']
    have hdc : dcObjective g h X = (bachExtReal F X : EReal) := by
      rw [dcObjective_of_ne_top (by rw [hgX]; exact EReal.coe_ne_top _), hgX, hhX,
        ← EReal.coe_sub, prop_LE_sub hEq X]
    exact ⟨hdc, by rw [hdc, EReal.toReal_coe]⟩
  have hoff : ∀ X ∉ rowAntitoneUnitMat n m, dcObjective g h X = ⊤ := fun X hX ↦ by
    have hgX : g X = ⊤ := by
      dsimp only [g]
      rw [VariationalAnalysis.charIndicator_of_notMem hX,
        EReal.add_top_of_ne_bot (bachExt_ne_bot G X)]
    exact dcObjective_eq_top_of_eq_top hgX
  obtain ⟨hinf, hfwd, hbwd⟩ := prop_equivContRel hF0
  have him : (fun X ↦ (dcObjective g h X).toReal) '' rowAntitoneUnitMat n m =
      bachExtReal F '' rowAntitoneUnitMat n m := by
    ext r; constructor
    · rintro ⟨X, hX, rfl⟩; exact ⟨X, hX, (hon X hX).2.symm⟩
    · rintro ⟨X, hX, rfl⟩; exact ⟨X, hX, (hon X hX).2⟩
  refine ⟨hg, hh, hon, hoff, by rw [hinf, him], fun xstar hxstar ↦ ?_,
    fun Xstar hXstar hmin ↦ ?_⟩
  · have hmin' := hfwd xstar hxstar
    rw [isMinOn_iff] at hmin' ⊢
    intro X hX
    rw [(hon _ (rowAntitoneBinMat_subset_rowAntitoneUnitMat n m
      (thetaInv_mem_rowAntitoneBinMat xstar))).2, (hon X hX).2]
    exact hmin' X hX
  · refine hbwd Xstar hXstar ?_
    rw [isMinOn_iff] at hmin ⊢
    intro X hX
    rw [← (hon Xstar hXstar).2, ← (hon X hX).2]
    exact hmin X hX

/-- **DCA subproblem equivalence (`DSMinIntegerLattice.tex:224-228`)**: minimizing the linear-tilted
extension `g_↓(X) - ⟨Y, X⟩_F` over `[0, 1]_↓^{n×m}` is equivalent to minimizing the normalized
submodular discrete function `F_Y(x) = G(x) - ∑ i, ∑ j < x_i, Y_{i, j}` over `[0:m]^n`. -/
theorem subproblem_equiv_submod {n m : ℕ} {G : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hGsub : IsSubmodularOn Set.univ G) (Y : Matrix (Fin n) (Fin m) ℝ) :
    let F_Y : (Fin n → Fin (m + 1)) → ℝ := fun x ↦ G x - modularMatrixFun Y x
    F_Y 0 = 0 ∧ IsSubmodularOn Set.univ F_Y ∧
      (∀ X ∈ rowAntitoneUnitMat n m,
        bachExtReal G X - frobeniusPairing n m X Y = bachExtReal F_Y X) ∧
      sInf (Set.range F_Y) =
        sInf ((fun X ↦ bachExtReal G X - frobeniusPairing n m X Y) '' rowAntitoneUnitMat n m) ∧
      (∀ xstar : Fin n → Fin (m + 1), IsMinOn F_Y Set.univ xstar →
        IsMinOn (fun X ↦ bachExtReal G X - frobeniusPairing n m X Y)
          (rowAntitoneUnitMat n m) (thetaInv xstar)) ∧
      (∀ Xstar ∈ rowAntitoneUnitMat n m,
        IsMinOn (fun X ↦ bachExtReal G X - frobeniusPairing n m X Y)
          (rowAntitoneUnitMat n m) Xstar →
        IsMinOn F_Y Set.univ (roundMatrix F_Y Xstar)) := by
  intro F_Y
  have hFY0 : F_Y 0 = 0 := by simp [F_Y, hG0]
  have hFYsub : IsSubmodularOn Set.univ F_Y :=
    isSubmodularOn_sub_isModularOn hGsub (isModularOn_univ_modularMatrixFun Y)
  have hsub_eq : ∀ X ∈ rowAntitoneUnitMat n m,
      bachExtReal G X - frobeniusPairing n m X Y = bachExtReal F_Y X := fun X hX ↦ by
    have hX' := rowAntitoneUnitMat_subset_rowAntitoneMat n m hX
    have hext := prop_LE_sub (fun x ↦ rfl : ∀ x, F_Y x = G x - modularMatrixFun Y x) X
    rw [hext, bachExtReal_modularMatrixFun Y hX', frobeniusPairing_symm]
  obtain ⟨hinf, hfwd, hbwd⟩ := prop_equivContRel hFY0
  have him : (fun X ↦ bachExtReal G X - frobeniusPairing n m X Y) '' rowAntitoneUnitMat n m =
      bachExtReal F_Y '' rowAntitoneUnitMat n m := by
    ext r; constructor
    · rintro ⟨X, hX, rfl⟩; exact ⟨X, hX, (hsub_eq X hX).symm⟩
    · rintro ⟨X, hX, rfl⟩; exact ⟨X, hX, hsub_eq X hX⟩
  refine ⟨hFY0, hFYsub, hsub_eq, by rw [hinf, him], fun xstar hxstar ↦ ?_,
    fun Xstar hXstar hmin ↦ ?_⟩
  · have hmin' := hfwd xstar hxstar
    rw [isMinOn_iff] at hmin' ⊢
    intro X hX
    rw [hsub_eq _ (rowAntitoneBinMat_subset_rowAntitoneUnitMat n m
      (thetaInv_mem_rowAntitoneBinMat xstar)), hsub_eq X hX]
    exact hmin' X hX
  · refine hbwd Xstar hXstar ?_
    rw [isMinOn_iff] at hmin ⊢
    intro X hX
    rw [← hsub_eq Xstar hXstar, ← hsub_eq X hX]
    exact hmin X hX

/-- Inexact `ε_x`-solution conversion between the continuous DCA subproblem
`min_{X ∈ [0,1]_↓} g_↓(X) - ⟨Y, X⟩_F` and the discrete submodular problem `min_x F_Y(x)`
(`DSMinIntegerLattice.tex:229-230`): an `ε_x`-minimizer `Xtilde` produces an `ε_x`-minimizer
of `F_Y` via `Θ` (when integral) or `roundMatrix F_Y`, and conversely via `Θ⁻¹`. -/
theorem subproblem_eps_min_to_discrete {n m : ℕ} {G : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hGsub : IsSubmodularOn Set.univ G) (Y : Matrix (Fin n) (Fin m) ℝ)
    {ε_x : ℝ} :
    let F_Y : (Fin n → Fin (m + 1)) → ℝ := fun x ↦ G x - modularMatrixFun Y x
    let g := fun X ↦ bachExt G X + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) X
    (∀ Xtilde : Matrix (Fin n) (Fin m) ℝ, Xtilde ∈ rowAntitoneUnitMat n m →
      (∀ X : Matrix (Fin n) (Fin m) ℝ,
        g Xtilde - (frobeniusPairing n m Xtilde Y : EReal) ≤
          g X - (frobeniusPairing n m X Y : EReal) + (ε_x : EReal)) →
      let xnext := by
        classical exact if Xtilde ∈ rowAntitoneBinMat n m then thetaMap Xtilde
          else roundMatrix F_Y Xtilde
      ∀ x : Fin n → Fin (m + 1), F_Y xnext ≤ F_Y x + ε_x) ∧
    (∀ xstar : Fin n → Fin (m + 1), (∀ x, F_Y xstar ≤ F_Y x + ε_x) →
      ∀ X : Matrix (Fin n) (Fin m) ℝ,
        g (thetaInv xstar) - (frobeniusPairing n m (thetaInv xstar) Y : EReal) ≤
          g X - (frobeniusPairing n m X Y : EReal) + (ε_x : EReal)) := by
  intro F_Y g
  obtain ⟨hFY0, _, hsub_eq, _, _, _⟩ := subproblem_equiv_submod hG0 hGsub Y
  have hgx_val : ∀ X ∈ rowAntitoneUnitMat n m,
      g X - (frobeniusPairing n m X Y : EReal) = (bachExtReal F_Y X : EReal) := fun X hX ↦ by
    have hX' := rowAntitoneUnitMat_subset_rowAntitoneMat n m hX
    have hgX : g X = (bachExtReal G X : EReal) := by simp [g, hX', hX]
    rw [hgX, ← EReal.coe_sub, hsub_eq X hX]
  refine ⟨fun Xtilde hXtilde hmin ↦ ?_, fun xstar hxstar X ↦ ?_⟩
  · classical
    intro xnext x
    have hreal : bachExtReal F_Y Xtilde ≤ F_Y x + ε_x := by
      have hX := hmin (thetaInv x)
      have htx : thetaInv x ∈ rowAntitoneUnitMat n m :=
        rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat x)
      rw [hgx_val Xtilde hXtilde, hgx_val (thetaInv x) htx, bachExtReal_thetaInv hFY0 x,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hX
      exact hX
    have hle_round : F_Y xnext ≤ bachExtReal F_Y Xtilde := by
      dsimp only [xnext]
      split_ifs with hbin
      · rw [(prop_LE_extension hFY0 hbin).1]
      · exact prop_LE_round hFY0 hXtilde
    linarith
  · by_cases hX : X ∈ rowAntitoneUnitMat n m
    · have htx : thetaInv xstar ∈ rowAntitoneUnitMat n m :=
        rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat xstar)
      rw [hgx_val (thetaInv xstar) htx, hgx_val X hX, bachExtReal_thetaInv hFY0 xstar,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      have h1 := hxstar (roundMatrix F_Y X)
      have h2 := prop_LE_round (F := F_Y) hFY0 hX
      linarith
    · have hgX : g X = ⊤ := by
        dsimp only [g]
        rw [VariationalAnalysis.charIndicator_of_notMem hX,
          EReal.add_top_of_ne_bot (bachExt_ne_bot G X)]
      rw [hgX, EReal.top_sub (EReal.coe_ne_top _), EReal.top_add_coe]
      exact le_top

end VariationalAndSubproblems

end Papers.arxiv_2506_07952
