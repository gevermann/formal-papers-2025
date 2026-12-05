module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07373.SerreGraphLaplacian
public import TauCeti.RingTheory.PowerSeries.Log
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The Ihara Zeta Function, Ihara's Determinant Formula, and Hashimoto's Formula

Formalizes §3.4 of Gambheera and Vallières (`arXiv:2508.07373v1`) on `TauCeti.SerreGraph`:
proper (tailless) reduced closed paths, the Ihara zeta power series
`Z_Y(u) = exp(∑_{k ≥ 1} N_k u^k / k) ∈ ℚ⟦u⟧`, the three-term polynomial
`h_Y(u) = det(I - A u + (D - I) u²) ∈ ℤ[u]`, the Euler-characteristic factor
`c_Y(u) = (1 - u²)^{-χ(Y)}`, Ihara's three-term determinant formula via the Hashimoto
edge-adjacency trace identity and Bass's block matrix factorization, Jacobi's derivative formula
for determinants under arbitrary algebra derivations, and Hashimoto's special-value derivative
formula `h_Y'(1) = -2 χ(Y) κ(Y)`.

## Main declarations

- `Papers.arxiv_2508_07373.IsProperReducedClosed`,
  `Papers.arxiv_2508_07373.numReducedClosedPaths`: proper reduced closed paths in `Y` and
  counts `N_k` of proper reduced closed paths of length `k`.
- `Papers.arxiv_2508_07373.iharaZeta`: the Ihara zeta formal power series `Z_Y(u) ∈ ℚ⟦u⟧`.
- `Papers.arxiv_2508_07373.iharaHMatrix`, `Papers.arxiv_2508_07373.iharaHPoly`: the
  three-term matrix `I - A u + (D - I) u²` and its determinant `h_Y(u) ∈ ℤ[u]`.
- `Papers.arxiv_2508_07373.oneSubXSqUnit`, `Papers.arxiv_2508_07373.iharaCFactor`: the unit
  `1 - u² ∈ (ℚ⟦u⟧)ˣ` and Euler-characteristic factor `c_Y(u) = (1 - u²)^{-χ(Y)}`.
- `Papers.arxiv_2508_07373.derivation_det`: Jacobi's formula `D(det M) = tr(adj(M) · M.map D)`
  for any `R`-algebra derivation `D`.
- `Papers.arxiv_2508_07373.ihara`: Ihara's determinant formula establishing `Z_Y(u)⁻¹ =
  (1 - u²)^{-χ(Y)} h_Y(u) ∈ ℤ[u]`.
- `Papers.arxiv_2508_07373.hashimoto`: Hashimoto's derivative formula `h_Y'(1) = -2 χ(Y) κ(Y)`
  for finite connected Serre graphs.

## Source correspondence

- §3.4:
  - Reduced closed path counts `N_k` and `Z_Y(u)`: `IsProperReducedClosed`,
    `numReducedClosedPaths`, `iharaZeta`.
  - Definitions of `c_Y(u)` and `h_Y(u) ∈ 1 + u ℤ[u]`: `iharaCFactor`, `iharaHPoly`,
    `eval_zero_iharaHPoly`, `eval_one_iharaHPoly`.
  - Theorem 3.4: `ihara`.
  - Theorem 3.5: `hashimoto`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix Polynomial
namespace Papers.arxiv_2508_07373
open TauCeti TauCeti.SerreGraph

/-! ### §3.4 The Ihara Zeta Function, Ihara's Formula, and Hashimoto's Formula -/

/-- A proper (tailless) reduced closed path in `Y`: nonempty, reduced, and with first dart
distinct from the reverse of its last dart. -/
def IsProperReducedClosed (Y : SerreGraph) {w : Y.V} (p : Y.Path w w) : Prop :=
  0 < p.length ∧ Path.IsReduced Y p ∧
    ∀ e₁ e₂, (Path.darts Y p).head? = some e₁ → (Path.darts Y p).getLast? = some e₂ →
      e₁ ≠ Y.rev e₂

/-- Unfolding characterization of `IsProperReducedClosed`. -/
theorem isProperReducedClosed_iff (Y : SerreGraph) {w : Y.V} (p : Y.Path w w) :
    IsProperReducedClosed Y p ↔ 0 < p.length ∧ Path.IsReduced Y p ∧
      ∀ e₁ e₂, (Path.darts Y p).head? = some e₁ → (Path.darts Y p).getLast? = some e₂ →
        e₁ ≠ Y.rev e₂ := by rfl

/-- The number `N_k` of proper reduced closed paths of length `k` in a Serre graph `Y`. -/
noncomputable def numReducedClosedPaths (Y : SerreGraph) (k : ℕ) : ℕ :=
  Nat.card (Σ w : Y.V, {p : Y.Path w w // p.length = k ∧ IsProperReducedClosed Y p})

/-- Unfolding equation for `numReducedClosedPaths`. -/
theorem numReducedClosedPaths_def (Y : SerreGraph) (k : ℕ) :
    numReducedClosedPaths Y k =
      Nat.card (Σ w : Y.V, {p : Y.Path w w // p.length = k ∧ IsProperReducedClosed Y p}) := by rfl

/-- The Ihara zeta function `Z_Y(u) = exp(∑_{k ≥ 1} N_k u^k / k) ∈ ℚ⟦u⟧` of a Serre graph `Y`. -/
noncomputable def iharaZeta (Y : SerreGraph) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst
    (PowerSeries.mk fun k ↦ if k = 0 then 0 else (numReducedClosedPaths Y k : ℚ) / k)

/-- Unfolding equation for `iharaZeta`. -/
theorem iharaZeta_def (Y : SerreGraph) :
    iharaZeta Y = (PowerSeries.exp ℚ).subst
      (PowerSeries.mk fun k ↦ if k = 0 then 0 else (numReducedClosedPaths Y k : ℚ) / k) := by rfl

@[simp] theorem constantCoeff_iharaZeta (Y : SerreGraph) :
    PowerSeries.constantCoeff (iharaZeta Y) = 1 :=
  PowerSeries.constantCoeff_subst_exp (by simp)

/-- The three-term Ihara matrix `I - A u + (D - I) u²` over `ℤ[X]`. -/
noncomputable def iharaHMatrix (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V] :
    Matrix Y.V Y.V ℤ[X] :=
  (1 : Matrix Y.V Y.V ℤ[X]) -
    (Polynomial.X : ℤ[X]) • (adjMatrix Y ℤ).map (Polynomial.C : ℤ →+* _) +
    (Polynomial.X : ℤ[X]) ^ 2 • (degMatrix Y ℤ - 1).map (Polynomial.C : ℤ →+* _)

/-- Unfolding equation for `iharaHMatrix`. -/
theorem iharaHMatrix_def (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V] :
    iharaHMatrix Y =
      (1 : Matrix Y.V Y.V ℤ[X]) -
        (Polynomial.X : ℤ[X]) • (adjMatrix Y ℤ).map (Polynomial.C : ℤ →+* _) +
        (Polynomial.X : ℤ[X]) ^ 2 • (degMatrix Y ℤ - 1).map (Polynomial.C : ℤ →+* _) := by rfl

/-- The three-term polynomial `h_Y(u) = det(I - A u + (D - I) u²) ∈ ℤ[u]` of `Y`. -/
noncomputable def iharaHPoly (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V] :
    Polynomial ℤ := (iharaHMatrix Y).det

/-- Unfolding equation `h_Y(u) = det(I - A u + (D - I) u²)` for `iharaHPoly`. -/
theorem iharaHPoly_def (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V] :
    iharaHPoly Y = (iharaHMatrix Y).det := by rfl

@[simp] theorem eval_zero_iharaHPoly (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E]
    [DecidableEq Y.V] : (iharaHPoly Y).eval 0 = 1 := by
  rw [iharaHPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have h1 : (Polynomial.evalRingHom (0 : ℤ)).mapMatrix (iharaHMatrix Y) = 1 :=
    Matrix.ext fun u v ↦ by by_cases h : u = v <;> simp [iharaHMatrix, Matrix.one_apply, h]
  rw [h1, Matrix.det_one]

/-- Evaluating `h_Y(u)` at `u = 1` yields the determinant of the integral Laplacian matrix `L`. -/
theorem eval_one_iharaHPoly_eq_det_laplacianMatrix (Y : SerreGraph) [Fintype Y.V]
    [Fintype Y.E] [DecidableEq Y.V] :
    (iharaHPoly Y).eval 1 = (laplacianMatrix Y ℤ).det := by
  rw [iharaHPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext u v
  by_cases h : u = v
  · subst h; simp [iharaHMatrix, laplacianMatrix_apply]
  · simp [iharaHMatrix, laplacianMatrix_apply, h]

@[simp] theorem eval_one_iharaHPoly (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E]
    [DecidableEq Y.V] [Nonempty Y.V] : (iharaHPoly Y).eval 1 = 0 := by
  rw [eval_one_iharaHPoly_eq_det_laplacianMatrix, det_laplacianMatrix_eq_zero]

/-- The unit `1 - X²` in `(PowerSeries ℚ)ˣ`. -/
noncomputable def oneSubXSqUnit : (PowerSeries ℚ)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp : IsUnit (PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)))).unit

@[simp] theorem coe_oneSubXSqUnit :
    (oneSubXSqUnit : PowerSeries ℚ) = 1 - (PowerSeries.X : PowerSeries ℚ) ^ 2 := by
  exact IsUnit.unit_spec _

/-- The Euler-characteristic factor `c_Y(u) = (1 - u²)^{-χ(Y)} ∈ ℚ⟦u⟧`. -/
noncomputable def iharaCFactor (Y : SerreGraph) : PowerSeries ℚ :=
  ((oneSubXSqUnit ^ (-eulerChar Y) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

/-- Unfolding equation for `iharaCFactor`. -/
theorem iharaCFactor_def (Y : SerreGraph) :
    iharaCFactor Y = ((oneSubXSqUnit ^ (-eulerChar Y) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rfl

@[simp] theorem constantCoeff_iharaCFactor (Y : SerreGraph) :
    PowerSeries.constantCoeff (iharaCFactor Y) = 1 := by
  let φ : (PowerSeries ℚ)ˣ →* ℚˣ := Units.map (PowerSeries.constantCoeff (R := ℚ)).toMonoidHom
  have hφ : φ oneSubXSqUnit = 1 := Units.ext (by simp [φ])
  have hz : φ (oneSubXSqUnit ^ (-eulerChar Y)) = 1 := by rw [map_zpow, hφ, one_zpow]
  exact congrArg Units.val hz

/-- When `-χ(Y) ≥ 0`, `iharaCFactor Y` equals the polynomial power `(1 - X²)^{-χ(Y)}` in `ℚ⟦X⟧`. -/
theorem iharaCFactor_eq_pow_of_nonneg (Y : SerreGraph) (h : 0 ≤ -eulerChar Y) :
    iharaCFactor Y = (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ (-eulerChar Y).toNat := by
  have hz : -eulerChar Y = ((-eulerChar Y).toNat : ℤ) := (Int.toNat_of_nonneg h).symm
  conv_lhs => rw [iharaCFactor, hz]
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_oneSubXSqUnit]

private lemma derivation_finset_prod {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [DecidableEq ι] (D : Derivation R S S) (s : Finset ι) (g : ι → S) :
    D (∏ i ∈ s, g i) = ∑ j ∈ s, (∏ i ∈ s.erase j, g i) * D (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, smul_eq_mul, smul_eq_mul, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hj),
      Finset.prod_insert fun h ↦ ha (Finset.mem_of_mem_erase h)]
    ring

/-- Jacobi's formula for any `R`-algebra derivation `D` on a square matrix `M` over `S`:
`D (det M) = tr (adj(M) · M.map D)`. -/
theorem derivation_det {R S α : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype α] [DecidableEq α] (D : Derivation R S S) (M : Matrix α α S) :
    D M.det = Matrix.trace (M.adjugate * M.map D) := by
  rw [Matrix.det_apply, map_sum]
  have h1 : ∀ σ : Equiv.Perm α, D (Equiv.Perm.sign σ • ∏ i : α, M (σ i) i) =
      ∑ j : α, Equiv.Perm.sign σ • ((∏ i ∈ Finset.univ.erase j, M (σ i) i) * D (M (σ j) j)) := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [hs, derivation_finset_prod, ← Finset.sum_neg_distrib]
  simp_rw [h1]; rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadj : ∀ k : α, M.adjugate j k * D (M k j) = ∑ σ : Equiv.Perm α,
      if σ j = k then Equiv.Perm.sign σ • ((∏ i ∈ Finset.univ.erase j, M (σ i) i) * D (M k j))
      else 0 := fun k ↦ by
    rw [Matrix.adjugate_apply, Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ j = k
    · have hprod : (∏ i ∈ Finset.univ.erase j, M.updateRow k (Pi.single j 1) (σ i) i) =
          ∏ i ∈ Finset.univ.erase j, M (σ i) i :=
        Finset.prod_congr rfl fun i hi ↦ congrFun (Matrix.updateRow_ne fun h ↦
          (Finset.ne_of_mem_erase hi) (σ.injective (h.trans hσ.symm))) i
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        show M.updateRow k (Pi.single j 1) (σ j) j = 1 by simp [hσ], one_mul, hprod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ, Finset.prod_eq_zero
        (Finset.mem_univ (σ.symm k)) (by
          simp [Pi.single_eq_of_ne fun h : σ.symm k = j ↦ hσ (by rw [← h, σ.apply_symm_apply])]),
        smul_zero, zero_mul]
  simp_rw [hadj]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]

private def hashimotoMatrix (Y : SerreGraph) [DecidableEq Y.V] [DecidableEq Y.E] :
    Matrix Y.E Y.E ℤ :=
  Matrix.of fun e₁ e₂ ↦ if Y.tgt e₁ = Y.src e₂ ∧ e₂ ≠ Y.rev e₁ then 1 else 0

section HashimotoTrace
variable (Y : SerreGraph)

private def DartSeg (m : ℕ) (e₀ eₘ : Y.E) : Type _ :=
  {p : Y.Path (Y.src e₀) (Y.tgt eₘ) // p.length = m + 1 ∧ Path.IsReduced Y p ∧
    (Path.darts Y p).head? = some e₀ ∧ (Path.darts Y p).getLast? = some eₘ}

private lemma dartSeg_ext {m : ℕ} {e₀ eₘ : Y.E} {x y : DartSeg Y m e₀ eₘ}
    (h : Path.darts Y x.1 = Path.darts Y y.1) : x = y := Subtype.ext (path_ext_of_darts Y h)

private noncomputable def dartSegZeroEquiv (e₀ eₘ : Y.E) :
    PLift (e₀ = eₘ) ≃ DartSeg Y 0 e₀ eₘ :=
  Equiv.ofBijective (fun h ↦ ⟨(Y.dart e₀).toPath.cast rfl (congrArg Y.tgt h.down),
    by rw [← Path.length_darts]; simp, by simp, by simp, by rcases h with ⟨rfl⟩; simp⟩)
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun ⟨p, hlen, _, hh, hl⟩ ↦ by
      have h1 : ∀ {u v : Y.V} (q : Y.Path u v), q.length = 1 →
          (Path.darts Y q).head? = some e₀ → (Path.darts Y q).getLast? = some eₘ →
          e₀ = eₘ ∧ Path.darts Y q = [e₀] := by
        intro u v q hq hh hl; cases q with
        | nil => cases hq
        | cons r f => cases r with
          | nil =>
            simp only [Path.darts_cons, Path.darts_nil, List.nil_append, List.head?_cons,
              List.getLast?_singleton, Option.some.injEq] at hh hl
            exact ⟨hh.symm.trans hl, by simp [hh]⟩
          | cons _ _ => simp at hq
      obtain ⟨heq, hd⟩ := h1 p hlen hh hl; exact ⟨⟨heq⟩, dartSeg_ext Y (by simp [hd])⟩⟩

private noncomputable def dartSegSuccEquiv (m : ℕ) (e₀ eₘ : Y.E) :
    (Σ e' : {e' : Y.E // Y.tgt e' = Y.src eₘ ∧ eₘ ≠ Y.rev e'}, DartSeg Y m e₀ e'.1) ≃
      DartSeg Y (m + 1) e₀ eₘ :=
  Equiv.ofBijective (fun x ↦
    let f : Y.tgt x.1.1 ⟶ Y.tgt eₘ := ⟨eₘ, x.1.2.1.symm, rfl⟩
    ⟨x.2.1.cons f, by simp [x.2.2.1], by
      change Path.IsReduced Y (x.2.1.comp f.toPath)
      rw [Path.isReduced_comp_iff]; refine ⟨x.2.2.2.1, by simp, fun d hd g hg ↦ ?_⟩
      rw [x.2.2.2.2.2, Option.mem_def, Option.some.injEq] at hd
      simp only [Path.darts_toPath, List.head?_cons, Option.mem_def, Option.some.injEq] at hg
      rw [← hg, ← hd]; exact x.1.2.2, by
      have hne_nil : Path.darts Y x.2.1 ≠ [] := fun h ↦ by
        have hl := Path.length_darts Y x.2.1; rw [h, x.2.2.1] at hl; cases hl
      rw [Path.darts_cons, List.head?_append_of_ne_nil _ hne_nil]; exact x.2.2.2.2.1, by simp [f]⟩)
    ⟨by
      rintro ⟨e₁, q₁⟩ ⟨e₂, q₂⟩ hEq
      have hd : Path.darts Y q₁.1 ++ [eₘ] = Path.darts Y q₂.1 ++ [eₘ] := by
        simpa using congrArg (fun s : DartSeg Y (m + 1) e₀ eₘ ↦ Path.darts Y s.1) hEq
      have hq := List.append_inj_left' hd rfl
      have he : e₁ = e₂ := Subtype.ext (Option.some.inj
        (q₁.2.2.2.2.symm.trans ((congrArg List.getLast? hq).trans q₂.2.2.2.2)))
      subst he; exact congrArg (Sigma.mk e₁) (dartSeg_ext Y hq), fun ⟨p, hlen, hred, hh, hl⟩ ↦ by
      have hdec : ∀ {u v : Y.V} (p : Y.Path u v), p.length = m + 2 → Path.IsReduced Y p →
          (Path.darts Y p).head? = some e₀ → (Path.darts Y p).getLast? = some eₘ →
          ∃ (e' : Y.E) (_ : Y.tgt e' = Y.src eₘ) (_ : eₘ ≠ Y.rev e') (q : Y.Path u (Y.tgt e')),
            q.length = m + 1 ∧ Path.IsReduced Y q ∧ (Path.darts Y q).head? = some e₀ ∧
            (Path.darts Y q).getLast? = some e' ∧ Path.darts Y p = Path.darts Y q ++ [eₘ] := by
        intro u v p hlen hred hh hl; cases p with
        | nil => cases hlen
        | @cons b _ q f => cases q with
          | nil => simp at hlen
          | @cons x _ r g =>
            simp only [Path.darts_cons, List.getLast?_append, List.getLast?_singleton,
              Option.some_or, Option.some.injEq] at hl
            obtain ⟨hqred, hfe⟩ := (Path.isReduced_cons_cons Y r g f).mp hred
            have htgt : Y.tgt g.1 = Y.src eₘ := g.2.2.trans (f.2.1.symm.trans (congrArg Y.src hl))
            have hqh : (Path.darts Y (r.cons g)).head? = some e₀ := by
              rwa [Path.darts_cons Y (r.cons g), List.head?_append_of_ne_nil _ (by simp)] at hh
            exact ⟨g.1, htgt, hl ▸ hfe, (r.cons g).cast rfl g.2.2.symm,
              by rw [← Path.length_darts, Path.darts_cast, Path.length_darts]
                 simp only [Quiver.Path.length_cons] at hlen ⊢; omega,
              by simpa using hqred, by simpa using hqh, by simp, by simp [hl]⟩
      obtain ⟨e', htgt, hne, q, hqlen, hqred, hqh, hql, hpq⟩ := hdec p hlen hred hh hl
      exact ⟨⟨⟨e', htgt, hne⟩, ⟨q, hqlen, hqred, hqh, hql⟩⟩, dartSeg_ext Y (by simp [hpq])⟩⟩

private noncomputable def closedPathEquivDartSeg (m : ℕ) :
    (Σ (e₀ : Y.E) (eₘ : {eₘ : Y.E // Y.tgt eₘ = Y.src e₀ ∧ e₀ ≠ Y.rev eₘ}),
      DartSeg Y m e₀ eₘ.1) ≃
      (Σ w : Y.V, {p : Y.Path w w // p.length = m + 1 ∧ IsProperReducedClosed Y p}) :=
  Equiv.ofBijective (fun x ↦ ⟨Y.src x.1, x.2.2.1.cast rfl x.2.1.2.1,
    by rw [← Path.length_darts, Path.darts_cast, Path.length_darts, x.2.2.2.1],
    by rw [← Path.length_darts, Path.darts_cast, Path.length_darts, x.2.2.2.1]; exact m.succ_pos,
    by simpa using x.2.2.2.2.1, fun d₁ d₂ h1 h2 ↦ by
      rw [Path.darts_cast, x.2.2.2.2.2.1, Option.some.injEq] at h1
      rw [Path.darts_cast, x.2.2.2.2.2.2, Option.some.injEq] at h2
      rw [← h1, ← h2]; exact x.2.1.2.2⟩) ⟨by
    rintro ⟨e₁, f₁, q₁⟩ ⟨e₂, f₂, q₂⟩ hEq
    have hd : Path.darts Y q₁.1 = Path.darts Y q₂.1 := by
      simpa using congrArg (fun z : Σ w : Y.V,
        {p : Y.Path w w // p.length = m + 1 ∧ IsProperReducedClosed Y p} ↦ Path.darts Y z.2.1) hEq
    have he : e₁ = e₂ := Option.some.inj
      (q₁.2.2.2.1.symm.trans ((congrArg List.head? hd).trans q₂.2.2.2.1))
    subst he; have hf : f₁ = f₂ := Subtype.ext (Option.some.inj
      (q₁.2.2.2.2.symm.trans ((congrArg List.getLast? hd).trans q₂.2.2.2.2)))
    subst hf; congr 2; exact dartSeg_ext Y hd, fun ⟨w, p, hlen, hpos, hred, htail⟩ ↦ by
    have hne_nil : Path.darts Y p ≠ [] := fun h ↦ by
      have hl := Path.length_darts Y p; rw [h, hlen] at hl; cases hl
    let e₀ := (Path.darts Y p).head hne_nil; let eₘ := (Path.darts Y p).getLast hne_nil
    have hh := List.head?_eq_some_head hne_nil; have hl := List.getLast?_eq_some_getLast hne_nil
    have hs := Path.src_eq_of_mem_head?_darts Y p (Option.mem_def.mpr hh)
    have ht := Path.tgt_eq_of_mem_getLast?_darts Y p (Option.mem_def.mpr hl)
    have hmk : ∀ (u : Y.V) (_ : u = w) (q : Y.Path u u) (_ : Path.darts Y q = Path.darts Y p)
        (hP : q.length = m + 1 ∧ IsProperReducedClosed Y q),
        (⟨u, q, hP⟩ : Σ w : Y.V, {p : Y.Path w w // p.length = m + 1 ∧ IsProperReducedClosed Y p}) =
          ⟨w, p, hlen, hpos, hred, htail⟩ := by
      rintro u rfl q hq hP; exact congrArg (Sigma.mk u) (Subtype.ext (path_ext_of_darts Y hq))
    exact ⟨⟨e₀, ⟨eₘ, ht.trans hs.symm, htail e₀ eₘ hh hl⟩, ⟨p.cast hs.symm ht.symm,
      by rw [← Path.length_darts, Path.darts_cast, Path.length_darts, hlen], by simpa using hred,
      by simpa using hh, by simpa using hl⟩⟩, hmk (Y.src e₀) hs _ (by simp) _⟩⟩

private instance instFiniteDartSeg [Finite Y.E] :
    ∀ (m : ℕ) (e₀ eₘ : Y.E), Finite (DartSeg Y m e₀ eₘ)
  | 0, e₀, eₘ => Finite.of_equiv _ (dartSegZeroEquiv Y e₀ eₘ)
  | m + 1, e₀, eₘ =>
    have : ∀ d : Y.E, Finite (DartSeg Y m e₀ d) := fun d ↦ instFiniteDartSeg m e₀ d
    Finite.of_equiv _ (dartSegSuccEquiv Y m e₀ eₘ)

private lemma card_dartSeg_eq_pow_apply [Fintype Y.E] [DecidableEq Y.V] [DecidableEq Y.E] :
    ∀ (m : ℕ) (e₀ eₘ : Y.E), (Nat.card (DartSeg Y m e₀ eₘ) : ℤ) = ((hashimotoMatrix Y) ^ m) e₀ eₘ
  | 0, e₀, eₘ => by
    rw [← Nat.card_congr (dartSegZeroEquiv Y e₀ eₘ), pow_zero]; by_cases h : e₀ = eₘ
    · subst h; rw [Nat.card_eq_one_iff_exists.mpr ⟨⟨rfl⟩, fun ⟨_⟩ ↦ rfl⟩]; simp
    · have : IsEmpty (PLift (e₀ = eₘ)) := ⟨fun ⟨heq⟩ ↦ h heq⟩; simp [h]
  | m + 1, e₀, eₘ => by
    classical
    let _ : ∀ d : Y.E, Fintype (DartSeg Y m e₀ d) := fun d ↦ Fintype.ofFinite _
    have hsum : (∑ x : {e' : Y.E // Y.tgt e' = Y.src eₘ ∧ eₘ ≠ Y.rev e'},
        (Fintype.card (DartSeg Y m e₀ x.1) : ℤ)) =
        ∑ e' ∈ Finset.univ.filter (fun e' : Y.E ↦ Y.tgt e' = Y.src eₘ ∧ eₘ ≠ Y.rev e'),
          (Fintype.card (DartSeg Y m e₀ e') : ℤ) :=
      (Finset.sum_subtype
        (Finset.univ.filter fun e' : Y.E ↦ Y.tgt e' = Y.src eₘ ∧ eₘ ≠ Y.rev e')
        (fun _ ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
        (fun e' ↦ (Fintype.card (DartSeg Y m e₀ e') : ℤ))).symm
    rw [← Nat.card_congr (dartSegSuccEquiv Y m e₀ eₘ), Nat.card_eq_fintype_card, Fintype.card_sigma,
      Nat.cast_sum, hsum, Finset.sum_filter, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, card_dartSeg_eq_pow_apply m e₀ e', hashimotoMatrix,
      Matrix.of_apply, mul_ite, mul_one, mul_zero]

private lemma trace_hashimotoMatrix_pow [Fintype Y.E] [DecidableEq Y.V]
    [DecidableEq Y.E] (m : ℕ) : Matrix.trace ((hashimotoMatrix Y) ^ (m + 1)) =
      (numReducedClosedPaths Y (m + 1) : ℤ) := by
  classical
  let _ : ∀ e₀ eₘ : Y.E, Fintype (DartSeg Y m e₀ eₘ) := fun _ _ ↦ Fintype.ofFinite _
  rw [numReducedClosedPaths, ← Nat.card_congr (closedPathEquivDartSeg Y m),
    Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum, pow_succ]
  simp only [Matrix.trace, Matrix.diag_apply]; refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  have hsum : (∑ x : {eₘ : Y.E // Y.tgt eₘ = Y.src e₀ ∧ e₀ ≠ Y.rev eₘ},
      (Fintype.card (DartSeg Y m e₀ x.1) : ℤ)) =
      ∑ eₘ ∈ Finset.univ.filter (fun eₘ : Y.E ↦ Y.tgt eₘ = Y.src e₀ ∧ e₀ ≠ Y.rev eₘ),
        (Fintype.card (DartSeg Y m e₀ eₘ) : ℤ) :=
    (Finset.sum_subtype
      (Finset.univ.filter fun eₘ : Y.E ↦ Y.tgt eₘ = Y.src e₀ ∧ e₀ ≠ Y.rev eₘ)
      (fun _ ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
      (fun eₘ ↦ (Fintype.card (DartSeg Y m e₀ eₘ) : ℤ))).symm
  rw [Fintype.card_sigma, Nat.cast_sum, hsum, Finset.sum_filter, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun eₘ _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, card_dartSeg_eq_pow_apply Y m e₀ eₘ, hashimotoMatrix,
    Matrix.of_apply, mul_ite, mul_one, mul_zero]

end HashimotoTrace

private noncomputable def iharaEdgeMatrix (Y : SerreGraph) [DecidableEq Y.V] [DecidableEq Y.E] :
    Matrix Y.E Y.E ℤ[X] :=
  (1 : Matrix Y.E Y.E ℤ[X]) -
    (Polynomial.X : ℤ[X]) • (hashimotoMatrix Y).map (Polynomial.C : ℤ →+* _)

private noncomputable def iharaEdgeDetPoly (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V]
    [DecidableEq Y.E] : Polynomial ℤ := (iharaEdgeMatrix Y).det

private lemma iharaZeta_mul_edgeDet_eq_one (Y : SerreGraph) [Fintype Y.E]
    [DecidableEq Y.V] [DecidableEq Y.E] :
    iharaZeta Y * ((iharaEdgeDetPoly Y).map (algebraMap ℤ ℚ) : PowerSeries ℚ) = 1 := by
  set T : Matrix Y.E Y.E ℚ := (hashimotoMatrix Y).map (algebraMap ℤ ℚ)
  set f : PowerSeries ℚ := ((iharaEdgeDetPoly Y).map (algebraMap ℤ ℚ) : PowerSeries ℚ)
  let M : Matrix Y.E Y.E (PowerSeries ℚ) :=
    (1 : Matrix Y.E Y.E (PowerSeries ℚ)) - (PowerSeries.X : PowerSeries ℚ) • T.map PowerSeries.C
  have hMdet : M.det = f := by
    let φ : Polynomial ℤ →+* PowerSeries ℚ :=
      (Polynomial.coeToPowerSeries.ringHom (R := ℚ)).comp (Polynomial.mapRingHom (algebraMap ℤ ℚ))
    have hd := φ.map_det (iharaEdgeMatrix Y)
    have hφC : ∀ z : ℤ, φ (Polynomial.C z) = PowerSeries.C (algebraMap ℤ ℚ z) := fun z ↦ by
      simp [φ]
    have hφX : φ Polynomial.X = PowerSeries.X := by simp [φ]
    have hmap : φ.mapMatrix (iharaEdgeMatrix Y) = M := Matrix.ext fun e₁ e₂ ↦ by
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, iharaEdgeMatrix, M, T,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, hφX, hφC]
      by_cases h : e₁ = e₂ <;> simp [Matrix.one_apply, h]
    rw [hmap] at hd; exact hd.symm
  have hf0 : PowerSeries.constantCoeff f = 1 := by
    have hd := (PowerSeries.constantCoeff (R := ℚ)).map_det M
    have h1 : (PowerSeries.constantCoeff (R := ℚ)).mapMatrix M = 1 :=
      Matrix.ext fun e₁ e₂ ↦ by by_cases h : e₁ = e₂ <;> simp [M, Matrix.one_apply, h]
    rw [← hMdet, hd, h1, Matrix.det_one]
  let G : Matrix Y.E Y.E (PowerSeries ℚ) :=
    Matrix.of fun e₁ e₂ ↦ PowerSeries.mk fun n ↦ (T ^ n) e₁ e₂
  have hGT_eq : ∀ e₁ e₂, (G * T.map (PowerSeries.C (R := ℚ))) e₁ e₂ =
      PowerSeries.mk fun n ↦ (T ^ (n + 1)) e₁ e₂ := fun e₁ e₂ ↦ by
    ext n; simp [G, Matrix.mul_apply, pow_succ]
  have hGM : G * M = 1 := Matrix.ext fun e₁ e₂ ↦ by
    dsimp only [M]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply,
      Matrix.smul_apply, hGT_eq]
    ext (_ | n) <;> by_cases h : e₁ = e₂ <;>
      simp [G, PowerSeries.coeff_succ_X_mul, Matrix.one_apply, h]
  have hadj : M.adjugate = f • G := by
    rw [← Matrix.one_mul M.adjugate, ← hGM, Matrix.mul_assoc, Matrix.mul_adjugate, hMdet,
      Matrix.mul_smul, Matrix.mul_one]
  let Dℚ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) := PowerSeries.derivative
  have hderivM : M.map Dℚ = -(T.map (PowerSeries.C (R := ℚ))) :=
    Matrix.ext fun e₁ e₂ ↦ by by_cases h : e₁ = e₂ <;> simp [M, Dℚ, h]
  have hlogDeriv : (PowerSeries.mk fun n ↦ -Matrix.trace (T ^ (n + 1))) * f = Dℚ f := by
    have hmk : (PowerSeries.mk fun n ↦ -Matrix.trace (T ^ (n + 1))) =
        -∑ e : Y.E, PowerSeries.mk (fun n ↦ (T ^ (n + 1)) e e) := by
      ext n; simp [Matrix.trace, Matrix.diag_apply]
    rw [← hMdet, derivation_det Dℚ M, hMdet, hadj, hderivM, hmk, neg_mul, Finset.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_apply,
      Matrix.smul_apply, hGT_eq, smul_eq_mul, Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have htrace : ∀ m : ℕ, Matrix.trace (T ^ (m + 1)) = (numReducedClosedPaths Y (m + 1) : ℚ) := by
    intro m; have hpow : T ^ (m + 1) = ((hashimotoMatrix Y) ^ (m + 1)).map (algebraMap ℤ ℚ) := by
      simp only [T, ← RingHom.mapMatrix_apply, ← map_pow]
    have htr_map : (((hashimotoMatrix Y) ^ (m + 1)).map (algebraMap ℤ ℚ)).trace =
        algebraMap ℤ ℚ ((hashimotoMatrix Y) ^ (m + 1)).trace := by
      simp [Matrix.trace, Matrix.diag_apply]
    rw [hpow, htr_map, trace_hashimotoMatrix_pow Y m]; simp
  set s : ℕ → ℚ := fun k ↦ if k = 0 then 0 else -(numReducedClosedPaths Y k : ℚ)
  have hlog_f : PowerSeries.logOf f = PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • s k := by
    rw [PowerSeries.logOf_eq_mk_iff hf0]; convert hlogDeriv using 2; ext n; simp [s, htrace]
  set g : PowerSeries ℚ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else (numReducedClosedPaths Y k : ℚ) / k
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  have hz0 : PowerSeries.constantCoeff (iharaZeta Y) = 1 := PowerSeries.constantCoeff_subst_exp hg0
  rw [← PowerSeries.logOf_inj (by simp [hz0, hf0]) PowerSeries.constantCoeff_one,
    PowerSeries.logOf_mul hz0 hf0, show iharaZeta Y = (PowerSeries.exp ℚ).subst g from rfl,
    PowerSeries.logOf_subst_exp hg0, hlog_f, PowerSeries.logOf_one]
  ext (_ | k) <;> simp [g, s, div_eq_inv_mul]

private lemma det_one_sub_X_revMatrix (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.E] :
    Matrix.det ((1 : Matrix Y.E Y.E ℤ[X]) - (Polynomial.X : ℤ[X]) •
      (Matrix.of fun e₁ e₂ : Y.E ↦ if e₂ = Y.rev e₁ then (1 : ℤ) else 0).map Polynomial.C) =
      (1 - (Polynomial.X : ℤ[X]) ^ 2) ^ Nat.card Y.GeomEdge := by
  classical
  obtain ⟨O, hO⟩ := exists_isOrientation Y; let ev : O ⊕ O ≃ Y.E := isOrientationDartEquiv Y hO
  let u : ℤ[X] := Polynomial.X
  set Jp : Matrix Y.E Y.E ℤ[X] :=
    (Matrix.of fun e₁ e₂ : Y.E ↦ if e₂ = Y.rev e₁ then (1 : ℤ) else 0).map Polynomial.C
  let I_O : Matrix O O ℤ[X] := 1
  have hne_or : ∀ a b : O, a.1 ≠ Y.rev b.1 :=
    fun a b h ↦ IsOrientation.rev_notMem_of_mem Y hO b.1 b.2 (h ▸ a.2)
  rw [← Matrix.det_submatrix_equiv_self ev ((1 : Matrix Y.E Y.E ℤ[X]) - u • Jp)]
  have hsub : ((1 : Matrix Y.E Y.E ℤ[X]) - u • Jp).submatrix ev ev =
      Matrix.fromBlocks I_O (-u • I_O) (-u • I_O) I_O :=
    Matrix.ext fun i j ↦ by
      rcases i with x | x <;> rcases j with y | y <;>
        simp only [ev, Jp, I_O, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.map_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          isOrientationDartEquiv_inl, isOrientationDartEquiv_inr] <;>
        by_cases hxy : x = y
      · subst hxy; simp [hne_or x x]
      · have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        simp [hxy, hxy', hne_or y x]
      · subst hxy; simp [hne_or x x]
      · have hrev : Y.rev y.1 ≠ Y.rev x.1 := fun h ↦ hxy (Subtype.ext (Y.rev_injective h.symm))
        simp [hxy, hrev, hne_or x y]
      · subst hxy; simp [(hne_or x x).symm]
      · have hxy' : y.1 ≠ x.1 := fun h ↦ hxy (Subtype.ext h.symm)
        simp [hxy, hxy', (hne_or y x).symm]
      · subst hxy; simp [(hne_or x x).symm]
      · have hrev : Y.rev x.1 ≠ Y.rev y.1 := fun h ↦ hxy (Subtype.ext (Y.rev_injective h))
        simp [hxy, hrev, (hne_or x y).symm]
  have h1 : I_O - (-u • I_O) * (-u • I_O) = (1 - u ^ 2) • I_O :=
    Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [I_O, h, sq]
  rw [hsub, Matrix.det_fromBlocks_one₁₁, h1]; dsimp only [I_O]
  rw [Matrix.det_smul, Matrix.det_one, mul_one, ← Nat.card_eq_fintype_card (α := O),
    card_isOrientation_eq_card_geomEdge Y hO]

private lemma bass_block_identity (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V]
    [DecidableEq Y.E] :
    (1 - (Polynomial.X : ℤ[X]) ^ 2) ^ Fintype.card Y.V * iharaEdgeDetPoly Y =
      (1 - (Polynomial.X : ℤ[X]) ^ 2) ^ Nat.card Y.GeomEdge * iharaHPoly Y := by
  let S : Matrix Y.V Y.E ℤ := Matrix.of fun v e ↦ if Y.src e = v then 1 else 0
  let Tg : Matrix Y.V Y.E ℤ := Matrix.of fun v e ↦ if Y.tgt e = v then 1 else 0
  let J : Matrix Y.E Y.E ℤ := Matrix.of fun e₁ e₂ ↦ if e₂ = Y.rev e₁ then 1 else 0
  let T : Matrix Y.E Y.E ℤ := hashimotoMatrix Y
  have hTJ_add : T + J = Tgᵀ * S := by
    ext e₁ e₂; rw [Matrix.add_apply, Matrix.mul_apply]
    simp only [Tg, S, T, hashimotoMatrix, J, Matrix.transpose_apply, Matrix.of_apply, ite_mul,
      one_mul, zero_mul]
    rw [Finset.sum_eq_single (Y.tgt e₁) (fun _ _ h ↦ by simp [Ne.symm h])
      fun h ↦ absurd (Finset.mem_univ _) h]
    by_cases hrev : e₂ = Y.rev e₁; · subst hrev; simp
    by_cases ht : Y.tgt e₁ = Y.src e₂ <;> simp [hrev, ht, eq_comm]
  have hTJ_mul : T * J = Tgᵀ * Tg - 1 := by
    ext e₁ e₂; rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Finset.sum_eq_single (Y.rev e₂) (fun d _ hd ↦ by
        simp [J, show e₂ ≠ Y.rev d from fun h ↦ hd (by rw [h, Y.rev_rev])])
        fun h ↦ absurd (Finset.mem_univ _) h,
      Finset.sum_eq_single (Y.tgt e₁) (fun _ _ h ↦ by simp [Tg, Ne.symm h])
        fun h ↦ absurd (Finset.mem_univ _) h]
    simp only [T, hashimotoMatrix, Tg, J, Matrix.transpose_apply, Matrix.of_apply, Y.src_rev,
      ne_eq, Y.rev_injective.eq_iff, Y.rev_rev, ↓reduceIte, mul_one, one_mul]
    by_cases he : e₁ = e₂; · subst he; simp
    by_cases ht : Y.tgt e₁ = Y.tgt e₂ <;> simp [he, Ne.symm he, ht, eq_comm]
  have hSTg : S * Tgᵀ = adjMatrix Y ℤ := by
    ext v w; rw [Matrix.mul_apply, show adjMatrix Y ℤ v w = adjMatrix Y ℤ w v from
      congrFun (congrFun (isSymm_adjMatrix Y ℤ).eq w) v]
    simp only [S, Tg, adjMatrix_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul,
      zero_mul, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hTgTg : Tg * Tgᵀ = degMatrix Y ℤ := by
    ext v w; rw [Matrix.mul_apply]; by_cases hvw : v = w
    · subst hvw; simp only [Tg, degMatrix_apply_eq, Matrix.transpose_apply,
        Matrix.of_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_filter,
        and_self, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [valency_def, ← Nat.card_congr (incomingEquivOutgoing Y v), Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype (Finset.univ.filter fun e : Y.E ↦ Y.tgt e = v)
        fun e ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩).symm
    · rw [degMatrix_apply_ne _ _ hvw]; refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hv : Y.tgt e = v <;> simp [Tg, hv, hvw]
  let Cℤ : ℤ →+* ℤ[X] := Polynomial.C; let u : ℤ[X] := Polynomial.X
  let Sp := S.map Cℤ; let Tgp := Tg.map Cℤ; let Jp := J.map Cℤ; let Tp := T.map Cℤ
  let P : Matrix Y.V Y.E ℤ[X] := u • Sp - u ^ 2 • Tgp; let Q : Matrix Y.E Y.V ℤ[X] := Tgpᵀ
  have hQP : (1 - u • Tp) * (1 - u • Jp) = (1 - u ^ 2) • (1 : Matrix Y.E Y.E ℤ[X]) - Q * P := by
    have hadd_p : Tp + Jp = Q * Sp := Matrix.ext fun e₁ e₂ ↦ by
      simpa [Tp, Jp, Q, Tgp, Sp, Matrix.mul_apply] using
        congrArg Cℤ (congrFun (congrFun hTJ_add e₁) e₂)
    have hmul_p : Tp * Jp = Q * Tgp - 1 := Matrix.ext fun e₁ e₂ ↦ by
      have h := congrArg Cℤ (congrFun (congrFun hTJ_mul e₁) e₂)
      by_cases he : e₁ = e₂ <;> simpa [Tp, Jp, Q, Tgp, Matrix.mul_apply, Matrix.one_apply, he]
        using h
    have hexp : (1 - u • Tp) * (1 - u • Jp) = 1 - u • (Tp + Jp) + u ^ 2 • (Tp * Jp) := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
        smul_smul, ← sq, smul_add]
      exact Matrix.ext fun e₁ e₂ ↦ by simp; ring
    rw [hexp, hadd_p, hmul_p, show Q * P = u • (Q * Sp) - u ^ 2 • (Q * Tgp) by
      dsimp only [P]; rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]]
    exact Matrix.ext fun e₁ e₂ ↦ by simp; ring
  have hPQ : (1 - u ^ 2) • (1 : Matrix Y.V Y.V ℤ[X]) - P * Q = iharaHMatrix Y := by
    have h1 : Sp * Q = (adjMatrix Y ℤ).map Cℤ := Matrix.ext fun v w ↦ by
      simpa [Sp, Q, Tgp, Matrix.mul_apply] using congrArg Cℤ (congrFun (congrFun hSTg v) w)
    have h2 : Tgp * Q = (degMatrix Y ℤ).map Cℤ := Matrix.ext fun v w ↦ by
      simpa [Q, Tgp, Matrix.mul_apply] using congrArg Cℤ (congrFun (congrFun hTgTg v) w)
    rw [show P * Q = u • (Sp * Q) - u ^ 2 • (Tgp * Q) by
      dsimp only [P]; rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul], h1, h2]
    exact Matrix.ext fun v w ↦ by
      by_cases h : v = w
      · subst h; simp [iharaHMatrix, Cℤ, u]; ring
      · simp [iharaHMatrix, Cℤ, u, h]
  let L₁ : Matrix (Y.V ⊕ Y.E) (Y.V ⊕ Y.E) ℤ[X] := Matrix.fromBlocks 1 P Q ((1 - u ^ 2) • 1)
  have hdL : L₁.det = iharaEdgeDetPoly Y * ((1 : Matrix Y.E Y.E ℤ[X]) - u • Jp).det := by
    dsimp only [L₁, iharaEdgeDetPoly, iharaEdgeMatrix]
    rw [Matrix.det_fromBlocks_one₁₁, ← hQP, Matrix.det_mul]
  have hdR : L₁.det * (1 - u ^ 2) ^ Fintype.card Y.V =
      iharaHPoly Y * (1 - u ^ 2) ^ Fintype.card Y.E := by
    have hright : L₁ * Matrix.fromBlocks ((1 - u ^ 2) • (1 : Matrix Y.V Y.V ℤ[X])) 0 (-Q) 1 =
        Matrix.fromBlocks ((1 - u ^ 2) • (1 : Matrix Y.V Y.V ℤ[X]) - P * Q) P 0
          ((1 - u ^ 2) • (1 : Matrix Y.E Y.E ℤ[X])) := by
      dsimp only [L₁]; rw [Matrix.fromBlocks_multiply]
      simp [Matrix.mul_smul, Matrix.smul_mul, sub_eq_add_neg]
    have h := congrArg Matrix.det hright
    rwa [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one, Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_smul,
      Matrix.det_one, mul_one, hPQ] at h
  rw [hdL, det_one_sub_X_revMatrix Y, ← two_mul_card_geomEdge Y, mul_comm 2, pow_mul, sq] at hdR
  have hne : (1 - u ^ 2) ^ Nat.card Y.GeomEdge ≠ 0 :=
    pow_ne_zero _ fun h0 ↦ by simpa [u] using congrArg (Polynomial.eval 0) h0
  exact mul_right_cancel₀ hne (by linear_combination hdR)

/-- Ihara's three-term determinant formula for a finite Serre graph `Y`: `iharaZeta Y` is a unit
in `ℚ⟦u⟧` whose reciprocal lies in `ℤ[u]` and equals `(1 - u²)^{-χ(Y)} h_Y(u)`. -/
theorem ihara (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V] :
    IsUnit (iharaZeta Y) ∧
      (iharaZeta Y)⁻¹ =
        iharaCFactor Y * ((iharaHPoly Y).map (algebraMap ℤ ℚ) : PowerSeries ℚ) ∧
      ∃ P : Polynomial ℤ, iharaZeta Y * (P.map (algebraMap ℤ ℚ) : PowerSeries ℚ) = 1 ∧
        (P.map (algebraMap ℤ ℚ) : PowerSeries ℚ) =
          iharaCFactor Y * ((iharaHPoly Y).map (algebraMap ℤ ℚ) : PowerSeries ℚ) := by
  classical
  let P : Polynomial ℤ := iharaEdgeDetPoly Y
  have hmul1 : iharaZeta Y * (P.map (algebraMap ℤ ℚ) : PowerSeries ℚ) = 1 :=
    iharaZeta_mul_edgeDet_eq_one Y
  have hbass := congrArg
    ((Polynomial.coeToPowerSeries.ringHom (R := ℚ)).comp (Polynomial.mapRingHom (algebraMap ℤ ℚ)))
    (bass_block_identity Y)
  simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
    RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
    Polynomial.coe_X] at hbass
  have hc : iharaCFactor Y * (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ Fintype.card Y.V =
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ Nat.card Y.GeomEdge := by
    have hexp : -eulerChar Y + (Fintype.card Y.V : ℤ) = (Nat.card Y.GeomEdge : ℤ) := by
      rw [eul_form]; ring
    have hu := congrArg (Units.val : (PowerSeries ℚ)ˣ → PowerSeries ℚ)
      (zpow_add oneSubXSqUnit (-eulerChar Y) (Fintype.card Y.V : ℤ))
    rw [hexp, zpow_natCast, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, coe_oneSubXSqUnit] at hu
    exact hu.symm
  have hunitV : IsUnit ((1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ Fintype.card Y.V) := by
    rw [← coe_oneSubXSqUnit, ← Units.val_pow_eq_pow_val]; exact Units.isUnit _
  have hPeq : (P.map (algebraMap ℤ ℚ) : PowerSeries ℚ) =
      iharaCFactor Y * ((iharaHPoly Y).map (algebraMap ℤ ℚ) : PowerSeries ℚ) :=
    hunitV.mul_left_cancel (hbass.trans (by rw [← hc]; ring))
  have hisUnit : IsUnit (iharaZeta Y) := IsUnit.of_mul_eq_one _ hmul1
  have hinv : (iharaZeta Y)⁻¹ = (P.map (algebraMap ℤ ℚ) : PowerSeries ℚ) := by
    rw [← mul_one (iharaZeta Y)⁻¹, ← hmul1, ← mul_assoc,
      PowerSeries.inv_mul_cancel _ (by simp), one_mul]
  exact ⟨hisUnit, hinv.trans hPeq, P, hmul1, hPeq⟩

/-- Hashimoto's derivative formula for a finite connected Serre graph `Y`:
`h_Y'(1) = -2 χ(Y) κ(Y)`. -/
theorem hashimoto (Y : SerreGraph) [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V]
    (hY : Y.Connected) : (Polynomial.derivative (iharaHPoly Y)).eval 1 =
      -2 * eulerChar Y * (spanningTreeCount Y : ℤ) := by
  let M := iharaHMatrix Y
  have hjac : Polynomial.derivative (iharaHPoly Y) =
      Matrix.trace (M.adjugate * M.map Polynomial.derivative) :=
    derivation_det (Polynomial.derivative' : Derivation ℤ ℤ[X] ℤ[X]) M
  rw [hjac, ← Polynomial.coe_evalRingHom]
  have htr : (Polynomial.evalRingHom (1 : ℤ))
      (Matrix.trace (M.adjugate * M.map Polynomial.derivative)) =
      Matrix.trace (((Polynomial.evalRingHom (1 : ℤ)).mapMatrix M).adjugate *
        (Polynomial.evalRingHom (1 : ℤ)).mapMatrix (M.map Polynomial.derivative)) := by
    rw [← RingHom.map_adjugate, ← map_mul ((Polynomial.evalRingHom (1 : ℤ)).mapMatrix)]
    simp [Matrix.trace, Matrix.diag_apply]
  have hM1 : (Polynomial.evalRingHom (1 : ℤ)).mapMatrix M = laplacianMatrix Y ℤ :=
    Matrix.ext fun u v ↦ by
      by_cases h : u = v
      · subst h; simp [M, iharaHMatrix, laplacianMatrix_apply]
      · simp [M, iharaHMatrix, laplacianMatrix_apply, h]
  have hM1' : (Polynomial.evalRingHom (1 : ℤ)).mapMatrix (M.map Polynomial.derivative) =
      laplacianMatrix Y ℤ + Matrix.diagonal (fun v ↦ (valency Y v : ℤ) - 2) :=
    Matrix.ext fun u v ↦ by
      by_cases h : u = v
      · subst h; simp [M, iharaHMatrix, laplacianMatrix_apply]; ring
      · simp [M, iharaHMatrix, laplacianMatrix_apply, h]
  have : Nonempty Y.V := (Y.connected_iff.mp hY).1
  rw [htr, hM1, hM1', Matrix.mul_add, Matrix.adjugate_mul, det_laplacianMatrix_eq_zero Y ℤ,
    zero_smul, zero_add]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    adjugate_laplacianMatrix_eq_spanningTreeCount]
  rw [← Finset.mul_sum]
  have hsum : (∑ v : Y.V, ((valency Y v : ℤ) - 2)) = -2 * eulerChar Y := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_valency_eq_card_darts,
      ← two_mul_card_geomEdge, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, eul_form]
    push_cast; ring
  rw [hsum]; ring

end Papers.arxiv_2508_07373
