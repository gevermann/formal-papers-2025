module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xuan Vu, "Computing Polynomial
   Representation in Subrings of Multivariate Polynomial Rings", arXiv:2504.21708 (v1),
   https://arxiv.org/abs/2504.21708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.BaurStrassen
public import PaperLib.Computability.Circuit.FaddeevLeVerrier
public import Papers.arxiv_2504_21708.NewtonHensel

/-!
# Concrete Straight-Line Program Realization of Newton–Hensel Lifting

This module connects the division-free Baur–Strassen Jacobian circuit (`O(n L)`) and
Faddeev–LeVerrier determinant/adjugate circuit (`O(n^4)`) from
`PaperLib.Computability.Circuit` directly to the Newton–Hensel lifting step, arithmetic
cost model (`liftingStepCost`, `liftingTruncatedCost`), and Proposition 2.1 of Thi Xuan Vu,
*Computing Polynomial Representation in Subrings of Multivariate Polynomial Rings*
(`arXiv:2504.21708v1`, Section 2: Proposition 2.1, Algorithm 1, Lemma 2.4).

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms.

## Main declarations

- `Papers.«arxiv-2504.21708».systemPolyRename`,
  `Papers.«arxiv-2504.21708».seriesInputVec`,
  `Papers.«arxiv-2504.21708».aeval_seriesInputVec_rename`,
  `Papers.«arxiv-2504.21708».aeval_seriesInputVec_pderiv_rename`: canonical `Fin (n + m)`
  encoding of a polynomial system $P \in K[\mathbf{x}, \mathbf{u}]^n$ and its power-series
  evaluation vector $(\mathbf{v}, \mathbf{u}) \in E[[\mathbf{u}]]^{n + m}$.
- `Papers.«arxiv-2504.21708».newtonHenselStep`,
  `Papers.«arxiv-2504.21708».newtonLiftSeq_succ_eq_newtonHenselStep`,
  `Papers.«arxiv-2504.21708».newtonHenselStep_eq_sub_unitInv_mul_adjugate_mulVec`: single
  Newton–Hensel iteration step and its Cramer/adjugate representation.
- `Papers.«arxiv-2504.21708».exists_slp_newtonHenselStep`,
  `Papers.«arxiv-2504.21708».mul_le_twelve_mul_liftingStepCost`,
  `Papers.«arxiv-2504.21708».liftingCircuitTruncatedCost`,
  `Papers.«arxiv-2504.21708».liftingCircuitTruncatedCost_def`,
  `Papers.«arxiv-2504.21708».liftingCircuitTruncatedCost_le_mul`,
  `Papers.«arxiv-2504.21708».liftingCircuitTruncatedCost_le_mul_log`,
  `Papers.«arxiv-2504.21708».isSoftONat_liftingCircuitTruncatedCost`,
  `Papers.«arxiv-2504.21708».eval_slp_newtonHenselStep`,
  `Papers.«arxiv-2504.21708».newtonLiftSeq_succ_eq_slp_eval`: concrete division-free
  straight-line program of length $L' \le (4 n + 1) L + 2 n^4 + 5 n^2 + 5 \le 12 (n L + n^4)$
  computing $\det \mathrm{Jac}_{\mathbf{x}}(P)$ and
  $\mathrm{adj}(\mathrm{Jac}_{\mathbf{x}}(P)) \cdot P$, realizing `newtonHenselStep` over any
  field extension $E / K$ with one scalar power-series inversion, together with the concrete
  circuit truncated-lifting cost `liftingCircuitTruncatedCost` and its $O(c \cdot \cdot)$ and
  $\tilde{O}(2 c \cdot \cdot)$ bounds.
- `Papers.«arxiv-2504.21708».exists_slp_shiftedSystem_of_slp`,
  `Papers.«arxiv-2504.21708».evalAtZeroU_shiftedSystem`,
  `Papers.«arxiv-2504.21708».exists_slp_newtonHenselStep_shiftedSystem`,
  `Papers.«arxiv-2504.21708».exists_slp_newtonHenselStep_shiftedSystem_eval`: concrete
  $(L_1 + 2 n)$-gate straight-line program for the shifted representation system
  $\mathcal{Q} = (g_1 - u_1 - g_1(\alpha), \dots, g_n - u_n - g_n(\alpha))$, its
  $O(n L_1 + n^4)$-gate Newton–Hensel step circuit, step/truncated cost bounds, and direct
  power-series evaluation / `newtonLiftSeq` step realization.
- `Papers.«arxiv-2504.21708».proposition_2_1_circuit`: circuit-grounded version of
  Proposition 2.1 bundling unique formal power-series existence, exact truncation identities for
  `liftingAlg` and `liftingAlgRaw`, the concrete $O(n L + n^4)$-gate Newton–Hensel step
  circuit with `liftingCircuitTruncatedCost` linear and $\tilde{O}$ log bounds, and the uniform
  `IsSoftONat` complexity bounds on `liftingTruncatedCost` and `liftingCircuitTruncatedCost`.

## Source correspondence

- `main.tex` (Section 2, lines 281–491):
  - Proposition 2.1 (lines 281–298): `proposition_2_1_circuit`.
  - Algorithm 1 (lines 301–343) and Lemma 2.4 (lines 464–491):
    `newtonHenselStep`, `exists_slp_newtonHenselStep`, `mul_le_twelve_mul_liftingStepCost`,
    `liftingCircuitTruncatedCost`, `liftingCircuitTruncatedCost_le_mul`,
    `liftingCircuitTruncatedCost_le_mul_log`, `eval_slp_newtonHenselStep`.
  - Section 3 shifted system $\mathcal{Q}$ (lines 649–675): `exists_slp_shiftedSystem_of_slp`,
    `evalAtZeroU_shiftedSystem`, `exists_slp_newtonHenselStep_shiftedSystem`,
    `exists_slp_newtonHenselStep_shiftedSystem_eval`.
-/

public section

namespace Papers.arxiv_2504_21708

open Matrix

/-! ### 1. System SLP Encoding and Single Newton–Hensel Step -/

section SystemEncoding

/-- Reindex a polynomial system $P \in K[\mathbf{x}, \mathbf{u}]^n$ from `Fin n ⊕ Fin m` to
`Fin (n + m)` via `finSumFinEquiv` so that it can be represented by a
`StraightLineProgram K (n + m) L`. -/
noncomputable def systemPolyRename {K : Type*} [CommSemiring K] {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) : Fin n → MvPolynomial (Fin (n + m)) K :=
  fun i ↦ MvPolynomial.rename finSumFinEquiv (P i)

/-- Definitional expansion of `systemPolyRename`. -/
theorem systemPolyRename_def {K : Type*} [CommSemiring K] {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) :
    systemPolyRename P = fun i ↦ MvPolynomial.rename finSumFinEquiv (P i) := by rfl

/-- Componentwise evaluation of `systemPolyRename`. -/
@[simp, grind =] theorem systemPolyRename_apply {K : Type*} [CommSemiring K] {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (i : Fin n) :
    systemPolyRename P i = MvPolynomial.rename finSumFinEquiv (P i) := by rfl

/-- Concatenate a power-series vector $\mathbf{v} \in E[[\mathbf{u}]]^n$ with the power-series
indeterminates $\mathbf{u} = (X_1, \dots, X_m)$ into a `Fin (n + m)`-indexed input vector for
straight-line program evaluation. -/
noncomputable def seriesInputVec {E : Type*} [CommRing E] {n m : ℕ}
    (v : Fin n → MvPowerSeries (Fin m) E) : Fin (n + m) → MvPowerSeries (Fin m) E :=
  (Sum.elim v MvPowerSeries.X) ∘ finSumFinEquiv.symm

/-- Definitional expansion of `seriesInputVec`. -/
theorem seriesInputVec_def {E : Type*} [CommRing E] {n m : ℕ}
    (v : Fin n → MvPowerSeries (Fin m) E) :
    seriesInputVec v = (Sum.elim v MvPowerSeries.X) ∘ finSumFinEquiv.symm := by rfl

/-- Pointwise evaluation of `seriesInputVec`. -/
@[simp, grind =] theorem seriesInputVec_apply {E : Type*} [CommRing E] {n m : ℕ}
    (v : Fin n → MvPowerSeries (Fin m) E) (k : Fin (n + m)) :
    seriesInputVec v k = Sum.elim v MvPowerSeries.X (finSumFinEquiv.symm k) := by rfl

/-- On a primary variable index `finSumFinEquiv (Sum.inl i)`, `seriesInputVec v` returns `v i`. -/
theorem seriesInputVec_finSumFinEquiv_inl {E : Type*} [CommRing E] {n m : ℕ}
    (v : Fin n → MvPowerSeries (Fin m) E) (i : Fin n) :
    seriesInputVec v (finSumFinEquiv (Sum.inl i)) = v i := by
  simp [seriesInputVec]

/-- On a parameter variable index `finSumFinEquiv (Sum.inr l)`, `seriesInputVec v` returns
`MvPowerSeries.X l`. -/
theorem seriesInputVec_finSumFinEquiv_inr {E : Type*} [CommRing E] {n m : ℕ}
    (v : Fin n → MvPowerSeries (Fin m) E) (l : Fin m) :
    seriesInputVec v (finSumFinEquiv (Sum.inr l)) = MvPowerSeries.X l := by
  simp [seriesInputVec]

/-- Evaluating a `finSumFinEquiv`-renamed polynomial over $E$ at `seriesInputVec v` coincides
with `evalSeries`. -/
theorem aeval_seriesInputVec_rename_self {E : Type*} [CommRing E] {n m : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin m) E) (v : Fin n → MvPowerSeries (Fin m) E) :
    MvPolynomial.aeval (seriesInputVec v) (MvPolynomial.rename finSumFinEquiv p) =
      evalSeries p v := by
  rw [evalSeries_def, MvPolynomial.aeval_rename]
  congr 1
  ext s
  cases s <;> simp

/-- Evaluating a `finSumFinEquiv`-renamed polynomial over $K$ at `seriesInputVec v` in any
commutative $K$-algebra $E$ coincides with `evalSeries` of its base-change to $E$. -/
theorem aeval_seriesInputVec_rename {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    {n m : ℕ} (p : MvPolynomial (Fin n ⊕ Fin m) K) (v : Fin n → MvPowerSeries (Fin m) E) :
    MvPolynomial.aeval (seriesInputVec v) (MvPolynomial.rename finSumFinEquiv p) =
      evalSeries (MvPolynomial.map (algebraMap K E) p) v := by
  rw [evalSeries_def, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_rename]
  congr 1
  ext s
  cases s <;> simp

/-- Evaluating the `finSumFinEquiv`-renamed base-change of a polynomial at `seriesInputVec v`
coincides with `evalSeries` of the base-change. -/
theorem aeval_seriesInputVec_rename_map {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    {n m : ℕ} (p : MvPolynomial (Fin n ⊕ Fin m) K) (v : Fin n → MvPowerSeries (Fin m) E) :
    MvPolynomial.aeval (seriesInputVec v)
        (MvPolynomial.rename finSumFinEquiv (MvPolynomial.map (algebraMap K E) p)) =
      evalSeries (MvPolynomial.map (algebraMap K E) p) v :=
  aeval_seriesInputVec_rename_self (MvPolynomial.map (algebraMap K E) p) v

/-- Partial differentiation with respect to `finSumFinEquiv (Sum.inl j)` commutes with
`MvPolynomial.rename finSumFinEquiv`. -/
private theorem pderiv_rename_finSumFinEquiv_inl {K : Type*} [CommSemiring K] {n m : ℕ}
    (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin m) K) :
    MvPolynomial.pderiv (finSumFinEquiv (Sum.inl j)) (MvPolynomial.rename finSumFinEquiv p) =
      MvPolynomial.rename finSumFinEquiv (MvPolynomial.pderiv (Sum.inl j) p) :=
  MvPolynomial.pderiv_rename finSumFinEquiv.injective (Sum.inl j) p

/-- Evaluating the partial derivative of a `finSumFinEquiv`-renamed polynomial at
`seriesInputVec v` coincides with `evalSeries` of the corresponding base-changed partial
derivative. -/
theorem aeval_seriesInputVec_pderiv_rename {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
    {n m : ℕ} (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) E) :
    MvPolynomial.aeval (seriesInputVec v)
        (MvPolynomial.pderiv (finSumFinEquiv (Sum.inl j))
          (MvPolynomial.rename finSumFinEquiv p)) =
      evalSeries (MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.map (algebraMap K E) p)) v := by
  rw [pderiv_rename_finSumFinEquiv_inl, aeval_seriesInputVec_rename, MvPolynomial.pderiv_map]

/-- Evaluating the partial derivative of a `finSumFinEquiv`-renamed base-changed polynomial at
`seriesInputVec v` coincides with `evalSeries` of its partial derivative. -/
theorem aeval_seriesInputVec_pderiv_rename_map {K E : Type*} [CommRing K] [CommRing E]
    [Algebra K E] {n m : ℕ} (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) E) :
    MvPolynomial.aeval (seriesInputVec v)
        (MvPolynomial.pderiv (finSumFinEquiv (Sum.inl j))
          (MvPolynomial.rename finSumFinEquiv (MvPolynomial.map (algebraMap K E) p))) =
      evalSeries (MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.map (algebraMap K E) p)) v := by
  rw [pderiv_rename_finSumFinEquiv_inl, aeval_seriesInputVec_rename_self]

/-- Single Newton–Hensel iteration step
$\mathbf{v} \mapsto \mathbf{v} - \mathrm{Jac}_{\mathbf{x}}(P)(\mathbf{v}, \mathbf{u})^{-1}
P(\mathbf{v}, \mathbf{u})$ on formal power series vectors $\mathbf{v} \in K[[\mathbf{u}]]^n$. -/
noncomputable def newtonHenselStep {K : Type*} [CommRing K] {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (v : Fin n → MvPowerSeries (Fin m) K) :
    Fin n → MvPowerSeries (Fin m) K :=
  v - (jacobianXSeries P v)⁻¹.mulVec (evalSeriesVec P v)

/-- Definitional expansion of `newtonHenselStep`. -/
theorem newtonHenselStep_def {K : Type*} [CommRing K] {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (v : Fin n → MvPowerSeries (Fin m) K) :
    newtonHenselStep P v = v - (jacobianXSeries P v)⁻¹.mulVec (evalSeriesVec P v) := by rfl

/-- Componentwise expansion of `newtonHenselStep`. -/
@[simp, grind =] theorem newtonHenselStep_apply {K : Type*} [CommRing K] {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (v : Fin n → MvPowerSeries (Fin m) K)
    (i : Fin n) :
    newtonHenselStep P v i =
      v i - ((jacobianXSeries P v)⁻¹.mulVec (evalSeriesVec P v)) i := by rfl

/-- Each successor iterate of `newtonLiftSeq` is given by applying `newtonHenselStep`. -/
theorem newtonLiftSeq_succ_eq_newtonHenselStep {K : Type*} [CommRing K] {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) (k : ℕ) :
    newtonLiftSeq P α (k + 1) = newtonHenselStep P (newtonLiftSeq P α k) := by
  rw [newtonLiftSeq_succ, newtonHenselStep_def]

/-- Cramer/adjugate formula for `newtonHenselStep`: whenever $\det \mathrm{Jac}_{\mathbf{x}}(P)
(\mathbf{v}, \mathbf{u})$ is a unit in $K[[\mathbf{u}]]$, each component of the Newton–Hensel
step equals `v i - det⁻¹ * (adj(J) *ᵥ P(v, u)) i`. -/
theorem newtonHenselStep_eq_sub_unitInv_mul_adjugate_mulVec {K : Type*} [CommRing K] {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (v : Fin n → MvPowerSeries (Fin m) K)
    (hUnit : IsUnit (jacobianXSeries P v).det) (i : Fin n) :
    newtonHenselStep P v i =
      v i - ((hUnit.unit⁻¹ : (MvPowerSeries (Fin m) K)ˣ) : MvPowerSeries (Fin m) K) *
        ((jacobianXSeries P v).adjugate *ᵥ evalSeriesVec P v) i := by
  rw [newtonHenselStep_apply, Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← hUnit.unit_spec, Ring.inverse_unit]

end SystemEncoding

/-! ### 2. Concrete $O(n L + n^4)$ Newton–Hensel Step Straight-Line Program -/

section NewtonHenselSLP

/-- Append `M` inner products of length `d` to an existing straight-line program `γ` in `N`
variables that already computes `0` at `zeroIdx`, adding exactly `2 * M * d` gates. -/
private theorem appendDotProducts {K : Type*} [CommRing K] {N L : ℕ}
    (γ : StraightLineProgram K N L) (zeroIdx : Fin (N + L)) (hzero : γ.polyNodes zeroIdx = 0) :
    ∀ {M d : ℕ} (a b : Fin M → Fin d → Fin (N + L)),
      ∃ (L' : ℕ) (_ : L' = L + 2 * M * d) (γ' : StraightLineProgram K N L')
        (outIdx : Fin M → Fin (N + L')),
        (∀ k : Fin (N + L), γ'.polyNodes ⟨k.val, by omega⟩ = γ.polyNodes k) ∧
        ∀ i : Fin M,
          γ'.polyNodes (outIdx i) = ∑ j : Fin d, γ.polyNodes (a i j) * γ.polyNodes (b i j)
  | 0, _, _, _ =>
    ⟨L, by simp, γ, Fin.elim0, fun _ ↦ rfl, fun i ↦ Fin.elim0 i⟩
  | M + 1, d, a, b => by
    obtain ⟨L₁, hL₁, γ₁, outIdx₁, hpres₁, hout₁⟩ :=
      appendDotProducts γ zeroIdx hzero (M := M) (d := d)
        (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
    let z₁ : Fin (N + L₁) := ⟨zeroIdx.val, by omega⟩
    have hz₁ : γ₁.polyNodes z₁ = 0 := (hpres₁ zeroIdx).trans hzero
    let aLast : Fin d → Fin (N + L₁) := fun j ↦ ⟨(a (Fin.last M) j).val, by omega⟩
    let bLast : Fin d → Fin (N + L₁) := fun j ↦ ⟨(b (Fin.last M) j).val, by omega⟩
    let γ₂ : StraightLineProgram K N (L₁ + 2 * d) := γ₁.dotProductNodes z₁ aLast bLast
    let lastOut : Fin (N + (L₁ + 2 * d)) := Computability.StraightLineProgram.dotProductOutIdx z₁ d
    have hL₂ : L₁ + 2 * d = L + 2 * (M + 1) * d := by rw [hL₁]; ring
    let outIdx : Fin (M + 1) → Fin (N + (L₁ + 2 * d)) :=
      Fin.lastCases lastOut (fun i ↦ ⟨(outIdx₁ i).val, by omega⟩)
    refine ⟨L₁ + 2 * d, hL₂, γ₂, outIdx, ?_, ?_⟩
    · intro k
      exact (γ₁.dotProductNodes_polyNodes_castLE z₁ aLast bLast ⟨k.val, by omega⟩).trans (hpres₁ k)
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [outIdx, Fin.lastCases_last]
        rw [γ₁.dotProductNodes_polyNodes_outIdx z₁ aLast bLast hz₁]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpres₁ (a (Fin.last M) j), hpres₁ (b (Fin.last M) j)]
      · intro i'
        simp only [outIdx, Fin.lastCases_castSucc]
        exact (γ₁.dotProductNodes_polyNodes_castLE z₁ aLast bLast (outIdx₁ i')).trans (hout₁ i')

/-- **Concrete $O(n L + n^4)$ Newton–Hensel step straight-line program**: given a straight-line
program `γ` of length `L` computing `systemPolyRename P` over a characteristic-zero field `K`
with `0 < n`, chaining Baur–Strassen multi-output reverse-mode differentiation, Faddeev–LeVerrier
determinant/adjugate computation, and `n` inner products yields a division-free straight-line
program `γ'` of length
`L' ≤ (4 * n + 1) * L + 2 * n ^ 4 + 5 * n ^ 2 + 5 ≤ 12 * (n * L + n ^ 4)`
simultaneously computing the renamed Jacobian determinant and the renamed adjugate-residual
product `(polyJacobianX P).adjugate *ᵥ P`. -/
theorem exists_slp_newtonHenselStep {K : Type*} [Field K] [CharZero K] {n m L : ℕ}
    (hn : 0 < n) (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (γ : StraightLineProgram K (n + m) L) (hγ : γ.ComputesFamily (systemPolyRename P)) :
    ∃ (L' : ℕ) (_ : L' ≤ (4 * n + 1) * L + 2 * n ^ 4 + 5 * n ^ 2 + 5)
      (_ : L' ≤ 12 * (n * L + n ^ 4))
      (γ' : StraightLineProgram K (n + m) L') (detIdx : Fin (n + m + L'))
      (adjMulIdx : Fin n → Fin (n + m + L')),
      γ'.polyNodes detIdx = MvPolynomial.rename finSumFinEquiv (polyJacobianX P).det ∧
      ∀ i : Fin n, γ'.polyNodes (adjMulIdx i) =
        MvPolynomial.rename finSumFinEquiv (((polyJacobianX P).adjugate *ᵥ P) i) := by
  have hex : ∀ i : Fin n, ∃ out : Fin (n + m + L), γ.polyNodes out = systemPolyRename P i :=
    fun i ↦ (γ.computesPoly_iff (systemPolyRename P i)).mp
      ((γ.computesFamily_iff (systemPolyRename P)).mp hγ i)
  let outs : Fin n → Fin (n + m + L) := fun i ↦ Classical.choose (hex i)
  have houts : ∀ i : Fin n, γ.polyNodes (outs i) = MvPolynomial.rename finSumFinEquiv (P i) :=
    fun i ↦ Classical.choose_spec (hex i)
  have hnm : 0 < n + m := by omega
  obtain ⟨L₁, hL₁, hge₁, γ₁, jacIdx, hpres₁, hjac₁⟩ :=
    γ.exists_slp_jacobian_of_nodes hnm outs
  let matIdx : Fin n → Fin n → Fin (n + m + L₁) :=
    fun i j ↦ jacIdx i (finSumFinEquiv (Sum.inl j))
  let vecIdx : Fin n → Fin (n + m + L₁) := fun i ↦ ⟨(outs i).val, by omega⟩
  let φRen : MvPolynomial (Fin n ⊕ Fin m) K →+* MvPolynomial (Fin (n + m)) K :=
    (MvPolynomial.rename finSumFinEquiv).toRingHom
  let J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n + m)) K) :=
    φRen.mapMatrix (polyJacobianX P)
  have hmat : ∀ i j : Fin n, γ₁.polyNodes (matIdx i j) = J i j := by
    intro i j
    rw [hjac₁ i (finSumFinEquiv (Sum.inl j)), houts i, pderiv_rename_finSumFinEquiv_inl]
    simp only [J, φRen, RingHom.mapMatrix_apply, Matrix.map_apply, polyJacobianX_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hvec : ∀ i : Fin n, γ₁.polyNodes (vecIdx i) = MvPolynomial.rename finSumFinEquiv (P i) :=
    fun i ↦ (hpres₁ (outs i)).trans (houts i)
  obtain ⟨L_FL, hL_FL, γ_FL, detFL, adjFL, hdetFL, hadjFL⟩ :=
    Computability.StraightLineProgram.exists_slp_det_adjugate (K := K) hn
  let matFlat : Fin (n * n) → Fin (n + m + L₁) :=
    fun k ↦ matIdx (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let γ₂ : StraightLineProgram K (n + m) (L₁ + L_FL) := γ₁.compose matFlat γ_FL
  let detIdx₂ : Fin (n + m + (L₁ + L_FL)) :=
    Computability.StraightLineProgram.composeIdx matFlat L_FL detFL
  let adjIdx₂ : Fin n → Fin n → Fin (n + m + (L₁ + L_FL)) :=
    fun i j ↦ Computability.StraightLineProgram.composeIdx matFlat L_FL (adjFL i j)
  have hflat : (fun k : Fin (n * n) ↦ γ₁.polyNodes (matFlat k)) =
      (fun k : Fin (n * n) ↦ J (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) :=
    funext fun k ↦ hmat _ _
  have hdet₂ : γ₂.polyNodes detIdx₂ = J.det := by
    rw [γ₁.compose_polyNodes_right matFlat γ_FL detFL, hdetFL, hflat]
    exact Computability.aeval_genericMatrix_det J
  have hadj₂ : ∀ i j : Fin n, γ₂.polyNodes (adjIdx₂ i j) = J.adjugate i j := by
    intro i j
    rw [γ₁.compose_polyNodes_right matFlat γ_FL (adjFL i j), hadjFL i j, hflat]
    exact Computability.aeval_genericMatrix_adjugate J i j
  let γ₃ : StraightLineProgram K (n + m) (L₁ + L_FL + 1) := γ₂.appendZero hnm
  let z₃ : Fin (n + m + (L₁ + L_FL + 1)) :=
    Computability.StraightLineProgram.lastIdx (n + m) (L₁ + L_FL)
  have hz₃ : γ₃.polyNodes z₃ = 0 := γ₂.polyNodes_appendZero_last hnm
  let adjIdx₃ : Fin n → Fin n → Fin (n + m + (L₁ + L_FL + 1)) :=
    fun i j ↦ ⟨(adjIdx₂ i j).val, by omega⟩
  let vecIdx₃ : Fin n → Fin (n + m + (L₁ + L_FL + 1)) :=
    fun j ↦ ⟨(vecIdx j).val, by omega⟩
  obtain ⟨L', hL'_eq, γ', adjMulIdx, hpres', hmul⟩ :=
    appendDotProducts γ₃ z₃ hz₃ (M := n) (d := n) adjIdx₃ (fun _ j ↦ vecIdx₃ j)
  have hL'_exact : L' ≤ (4 * n + 1) * L + 2 * n ^ 4 + 5 * n ^ 2 + 5 := by
    have hsq : 2 * n * n = 2 * n ^ 2 := by ring
    have hlin : (4 * n + 1) * L = L + 4 * n * L := by ring
    omega
  have hL'_12 : L' ≤ 12 * (n * L + n ^ 4) := by
    have h1 : 1 ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have hL_le : L ≤ n * L := Nat.le_mul_of_pos_left L hn
    nlinarith
  let detIdx : Fin (n + m + L') := ⟨detIdx₂.val, by omega⟩
  refine ⟨L', hL'_exact, hL'_12, γ', detIdx, adjMulIdx, ?_, ?_⟩
  · have h1 := hpres' ⟨detIdx₂.val, by omega⟩
    have h2 := γ₂.polyNodes_appendZero_castLE hnm detIdx₂
    rw [h1.trans (h2.trans hdet₂), ← RingHom.map_det φRen (polyJacobianX P)]
    rfl
  · intro i
    rw [hmul i]
    have hadj_map := congrArg (fun M ↦ M i) (RingHom.map_adjugate φRen (polyJacobianX P))
    have hsum :
        ∑ j : Fin n, γ₃.polyNodes (adjIdx₃ i j) * γ₃.polyNodes (vecIdx₃ j) =
          ∑ j : Fin n,
            φRen ((polyJacobianX P).adjugate i j) * φRen (P j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ha : γ₃.polyNodes (adjIdx₃ i j) = φRen ((polyJacobianX P).adjugate i j) := by
        have h1 := (γ₂.polyNodes_appendZero_castLE hnm (adjIdx₂ i j)).trans (hadj₂ i j)
        have h2 := congrFun hadj_map j
        dsimp only [γ₃, adjIdx₃]
        simpa [J, RingHom.mapMatrix_apply] using h1.trans h2.symm
      have hv : γ₃.polyNodes (vecIdx₃ j) = φRen (P j) :=
        ((γ₂.polyNodes_appendZero_castLE hnm ⟨(vecIdx j).val, by omega⟩).trans
          (γ₁.compose_polyNodes_left matFlat γ_FL (vecIdx j))).trans (hvec j)
      rw [ha, hv]
    rw [hsum]
    change ∑ j : Fin n, φRen ((polyJacobianX P).adjugate i j) * φRen (P j) =
      φRen (((polyJacobianX P).adjugate *ᵥ P) i)
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Scaling the $O(n L + n^4)$ gate bound of `exists_slp_newtonHenselStep` by the series
multiplication cost $\mathcal{M}(2^{k+1}, m)$ yields at most `12 * liftingStepCost n L m M k`
scalar operations at lifting iteration `k`. -/
theorem mul_le_twelve_mul_liftingStepCost {n L L' m : ℕ}
    (hL' : L' ≤ 12 * (n * L + n ^ 4)) (M : ℕ → ℕ → ℕ) (k : ℕ) :
    L' * M (2 ^ (k + 1)) m ≤ 12 * liftingStepCost n L m M k := by
  rw [liftingStepCost_def, ← mul_assoc]
  exact Nat.mul_le_mul_right (M (2 ^ (k + 1)) m) hL'

/-- Truncated arithmetic operation count for iterating a concrete Newton–Hensel step circuit of
length `L_step` through `Nat.clog 2 (δ + 1) + 1` iterations at precision capped by `max 1 δ`. -/
def liftingCircuitTruncatedCost (L_step m : ℕ) (M : ℕ → ℕ → ℕ) (δ : ℕ) : ℕ :=
  L_step * ∑ k ∈ Finset.range (Nat.clog 2 (δ + 1) + 1), M (min (2 ^ (k + 1)) (max 1 δ)) m

/-- Definitional expansion of `liftingCircuitTruncatedCost`. -/
theorem liftingCircuitTruncatedCost_def (L_step m : ℕ) (M : ℕ → ℕ → ℕ) (δ : ℕ) :
    liftingCircuitTruncatedCost L_step m M δ =
      L_step *
        ∑ k ∈ Finset.range (Nat.clog 2 (δ + 1) + 1), M (min (2 ^ (k + 1)) (max 1 δ)) m := by
  rfl

/-- If the step circuit length satisfies `L_step ≤ c * (n * L + n ^ 4)`, then the truncated
circuit lifting cost is at most `c * liftingTruncatedCost n L m M δ`. -/
theorem liftingCircuitTruncatedCost_le_mul {c n L L_step m : ℕ}
    (hL : L_step ≤ c * (n * L + n ^ 4)) (M : ℕ → ℕ → ℕ) (δ : ℕ) :
    liftingCircuitTruncatedCost L_step m M δ ≤ c * liftingTruncatedCost n L m M δ := by
  rw [liftingCircuitTruncatedCost_def, liftingTruncatedCost_def, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hL

/-- Explicit soft-O log-factor bound for concrete circuit lifting: if
`L_step ≤ c * (n * L + n ^ 4)` and `M` is monotone and at least linear in degree for positive
parameter count `0 < m`, then
`liftingCircuitTruncatedCost L_step m M δ ≤ (2 * c) * B * (Nat.log 2 B + 2)`, where
`B = (n * L + n ^ 4) * M (max 1 δ) m`. -/
theorem liftingCircuitTruncatedCost_le_mul_log {c n L L_step m : ℕ}
    (hL : L_step ≤ c * (n * L + n ^ 4)) (M : ℕ → ℕ → ℕ) (δ : ℕ) (hm : 0 < m)
    (hmono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ m ≤ M d₂ m)
    (hlin : ∀ d m' : ℕ, 0 < m' → d ≤ M d m') :
    let B := (n * L + n ^ 4) * M (max 1 δ) m
    liftingCircuitTruncatedCost L_step m M δ ≤ (2 * c) * B * (Nat.log 2 B + 2) := by
  intro B
  calc
    liftingCircuitTruncatedCost L_step m M δ
      ≤ c * liftingTruncatedCost n L m M δ := liftingCircuitTruncatedCost_le_mul hL M δ
    _ ≤ c * (2 * B * (Nat.log 2 B + 2)) :=
        Nat.mul_le_mul_left c
          (liftingTruncatedCost_le_two_mul_log n L m δ M hmono (fun d ↦ hlin d m hm))
    _ = (2 * c) * B * (Nat.log 2 B + 2) := by ring

/-- Uniform multi-parameter soft-O bound for concrete circuit lifting: for any `0 < c` and any
series multiplication cost function `M` that is monotone in degree and at least linear in degree
for positive parameter counts `0 < m`, `liftingCircuitTruncatedCost` lies in
$\tilde{O}((n L + n^4) \mathcal{M}(\max(1, \delta), m))$ uniformly over all tuples
`(n, L, L_step, m, δ)` satisfying `L_step ≤ c * (n * L + n ^ 4)` and `0 < m`, with explicit
constant `2 * c` and exponent `1`. -/
theorem isSoftONat_liftingCircuitTruncatedCost (c : ℕ) (hc : 0 < c) (M : ℕ → ℕ → ℕ)
    (hmono : ∀ (m : ℕ) {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ m ≤ M d₂ m)
    (hlin : ∀ d m : ℕ, 0 < m → d ≤ M d m) :
    IsSoftONat
      (fun p : { q : ℕ × ℕ × ℕ × ℕ+ × ℕ // q.2.2.1 ≤ c * (q.1 * q.2.1 + q.1 ^ 4) } ↦
        liftingCircuitTruncatedCost p.1.2.2.1 p.1.2.2.2.1.val M p.1.2.2.2.2)
      (fun p : { q : ℕ × ℕ × ℕ × ℕ+ × ℕ // q.2.2.1 ≤ c * (q.1 * q.2.1 + q.1 ^ 4) } ↦
        (p.1.1 * p.1.2.1 + p.1.1 ^ 4) * M (max 1 p.1.2.2.2.2) p.1.2.2.2.1.val) := by
  rw [isSoftONat_def]
  refine ⟨2 * c, 1, by positivity, ?_⟩
  rintro ⟨⟨n, L, L_step, m, δ⟩, hL⟩
  simpa only [pow_one] using
    liftingCircuitTruncatedCost_le_mul_log hL M δ m.pos (hmono m.val) hlin

/-- **Concrete power-series evaluation of the Newton–Hensel step SLP over any field extension
$E / K$**: any straight-line program `γ'` satisfying the symbolic identities of
`exists_slp_newtonHenselStep` evaluates at `seriesInputVec v` to `(jacobianXSeries P_E v).det`
and `((jacobianXSeries P_E v).adjugate *ᵥ evalSeriesVec P_E v) i`, and whenever the Jacobian
determinant is a unit in $E[[\mathbf{u}]]$, realizes `newtonHenselStep P_E v` with one scalar
power-series inversion. -/
theorem eval_slp_newtonHenselStep {K E : Type*} [Field K] [Field E] [Algebra K E] {n m L' : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (γ' : StraightLineProgram K (n + m) L')
    (detIdx : Fin (n + m + L')) (adjMulIdx : Fin n → Fin (n + m + L'))
    (hdet : γ'.polyNodes detIdx = MvPolynomial.rename finSumFinEquiv (polyJacobianX P).det)
    (hadj : ∀ i : Fin n, γ'.polyNodes (adjMulIdx i) =
      MvPolynomial.rename finSumFinEquiv (((polyJacobianX P).adjugate *ᵥ P) i))
    (v : Fin n → MvPowerSeries (Fin m) E) :
    let P_E : Fin n → MvPolynomial (Fin n ⊕ Fin m) E :=
      fun i ↦ MvPolynomial.map (algebraMap K E) (P i)
    γ'.evalNodes (seriesInputVec v) detIdx = (jacobianXSeries P_E v).det ∧
      (∀ i : Fin n, γ'.evalNodes (seriesInputVec v) (adjMulIdx i) =
        ((jacobianXSeries P_E v).adjugate *ᵥ evalSeriesVec P_E v) i) ∧
      (∀ (hUnit : IsUnit (jacobianXSeries P_E v).det) (i : Fin n),
        newtonHenselStep P_E v i =
          v i - ((hUnit.unit⁻¹ : (MvPowerSeries (Fin m) E)ˣ) : MvPowerSeries (Fin m) E) *
            γ'.evalNodes (seriesInputVec v) (adjMulIdx i)) := by
  intro P_E
  let φ : MvPolynomial (Fin n ⊕ Fin m) K →+* MvPowerSeries (Fin m) E :=
    (MvPolynomial.aeval (seriesInputVec v)).toRingHom.comp
      (MvPolynomial.rename finSumFinEquiv).toRingHom
  have hφ : ∀ p : MvPolynomial (Fin n ⊕ Fin m) K,
      φ p = evalSeries (MvPolynomial.map (algebraMap K E) p) v := fun p ↦
    aeval_seriesInputVec_rename p v
  have hJ : φ.mapMatrix (polyJacobianX P) = jacobianXSeries P_E v := by
    ext i j
    simp [RingHom.mapMatrix_apply, hφ, P_E, MvPolynomial.pderiv_map]
  have heval_det : γ'.evalNodes (seriesInputVec v) detIdx = (jacobianXSeries P_E v).det := by
    rw [γ'.evalNodes_eq_aeval_polyNodes, hdet]
    change φ (polyJacobianX P).det = (jacobianXSeries P_E v).det
    rw [RingHom.map_det, hJ]
  have heval_adj : ∀ i : Fin n, γ'.evalNodes (seriesInputVec v) (adjMulIdx i) =
      ((jacobianXSeries P_E v).adjugate *ᵥ evalSeriesVec P_E v) i := by
    intro i
    rw [γ'.evalNodes_eq_aeval_polyNodes, hadj i]
    change φ (((polyJacobianX P).adjugate *ᵥ P) i) = _
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, hφ (P j)]
    have hAdjEntry := congrArg (fun M ↦ M i j) (RingHom.map_adjugate φ (polyJacobianX P))
    rw [hJ] at hAdjEntry
    simpa [RingHom.mapMatrix_apply, evalSeriesVec_apply, P_E] using
      congrArg (· * evalSeries (P_E j) v) hAdjEntry
  refine ⟨heval_det, heval_adj, fun hUnit i ↦ ?_⟩
  rw [heval_adj i]
  exact newtonHenselStep_eq_sub_unitInv_mul_adjugate_mulVec P_E v hUnit i

/-- Every iteration step `k ↦ k + 1` of `newtonLiftSeq P_E α` is realized by evaluating the
Newton–Hensel step circuit `γ'` at `seriesInputVec (newtonLiftSeq P_E α k)` together with a
single scalar power-series inversion of its determinant node. -/
theorem newtonLiftSeq_succ_eq_slp_eval {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n m L' : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → E)
    (hroot : ∀ i : Fin n, evalAtZeroU (MvPolynomial.map (algebraMap K E) (P i)) α = 0)
    (hdet0 : IsUnit (jacobianXAtZero (fun i ↦ MvPolynomial.map (algebraMap K E) (P i)) α).det)
    (γ' : StraightLineProgram K (n + m) L') (detIdx : Fin (n + m + L'))
    (adjMulIdx : Fin n → Fin (n + m + L'))
    (hdet : γ'.polyNodes detIdx = MvPolynomial.rename finSumFinEquiv (polyJacobianX P).det)
    (hadj : ∀ i : Fin n, γ'.polyNodes (adjMulIdx i) =
      MvPolynomial.rename finSumFinEquiv (((polyJacobianX P).adjugate *ᵥ P) i))
    (k : ℕ) (i : Fin n) :
    let P_E : Fin n → MvPolynomial (Fin n ⊕ Fin m) E :=
      fun j ↦ MvPolynomial.map (algebraMap K E) (P j)
    let hUnit : IsUnit (jacobianXSeries P_E (newtonLiftSeq P_E α k)).det :=
      isUnit_det_jacobianXSeries_newtonLiftSeq hroot hdet0 k
    newtonLiftSeq P_E α (k + 1) i =
      newtonLiftSeq P_E α k i -
        ((hUnit.unit⁻¹ : (MvPowerSeries (Fin m) E)ˣ) : MvPowerSeries (Fin m) E) *
          γ'.evalNodes (seriesInputVec (newtonLiftSeq P_E α k)) (adjMulIdx i) := by
  intro P_E hUnit
  rw [newtonLiftSeq_succ_eq_newtonHenselStep]
  exact (eval_slp_newtonHenselStep P γ' detIdx adjMulIdx hdet hadj
    (newtonLiftSeq P_E α k)).2.2 hUnit i

end NewtonHenselSLP

/-! ### 3. Concrete SLP for the Shifted Representation System -/

section ShiftedSystemSLP

/-- Reindex a node of a length-`L` program in `n` variables into the first `n` inputs and `L`
computed gates of a length-`L` program in `n + m` variables. -/
private def embedInlIdx (n m L : ℕ) (idx : Fin (n + L)) : Fin (n + m + L) :=
  if h : idx.val < n then ⟨idx.val, by omega⟩ else ⟨n + m + (idx.val - n), by omega⟩

private theorem embedInlIdx_castLE (n m L : ℕ) (idx : Fin (n + L)) :
    embedInlIdx n m (L + 1) ⟨idx.val, by omega⟩ =
      ⟨(embedInlIdx n m L idx).val, by omega⟩ := by
  apply Fin.ext
  dsimp only [embedInlIdx]
  split_ifs <;> rfl

private theorem embedInlIdx_lastIdx (n m L : ℕ) :
    embedInlIdx n m (L + 1) (Computability.StraightLineProgram.lastIdx n L) =
      Computability.StraightLineProgram.lastIdx (n + m) L := by
  apply Fin.ext
  dsimp only [embedInlIdx]
  split_ifs with h
  · simp [Computability.StraightLineProgram.lastIdx_def] at h
  · simp [Computability.StraightLineProgram.lastIdx_def]

/-- Embed a straight-line program in `n` variables into `n + m` variables (acting on the first
`n` input coordinates) without changing its length `L`. -/
private def embedInl {K : Type*} {n m : ℕ} :
    {L : ℕ} → StraightLineProgram K n L → StraightLineProgram K (n + m) L
  | 0, .nil => .nil
  | L + 1, .snoc prog instr => (embedInl prog).snoc (instr.mapIdx (embedInlIdx n m L))

private theorem embedInl_polyNodes {K : Type*} [CommRing K] {n m : ℕ} :
    ∀ {L : ℕ} (γ : StraightLineProgram K n L) (idx : Fin (n + L)),
      (embedInl (m := m) γ).polyNodes (embedInlIdx n m L idx) =
        MvPolynomial.rename (finSumFinEquiv ∘ Sum.inl) (γ.polyNodes idx)
  | 0, .nil, idx => by
    have hlt : idx.val < n := by omega
    have hidx : embedInlIdx n m 0 idx = ⟨idx.val, by omega⟩ := by
      dsimp only [embedInlIdx]; exact dite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)
    rw [embedInl, hidx, Computability.StraightLineProgram.polyNodes_nil,
      Computability.StraightLineProgram.polyNodes_nil, MvPolynomial.rename_X]
    congr 1
  | L + 1, .snoc prog instr, idx => by
    by_cases h : idx.val < n + L
    · let idx' : Fin (n + L) := ⟨idx.val, h⟩
      have hidx : idx = ⟨idx'.val, by omega⟩ := rfl
      rw [hidx, embedInl, embedInlIdx_castLE,
        Computability.StraightLineProgram.polyNodes_snoc_castLE,
        Computability.StraightLineProgram.polyNodes_snoc_castLE]
      exact embedInl_polyNodes prog idx'
    · have hlast : idx = Computability.StraightLineProgram.lastIdx n L := by
        apply Fin.ext; simp [Computability.StraightLineProgram.lastIdx_def]; omega
      rw [hlast, embedInl, embedInlIdx_lastIdx,
        Computability.StraightLineProgram.polyNodes_snoc_last,
        Computability.StraightLineProgram.polyNodes_snoc_last,
        Computability.SLPInstr.eval_mapIdx,
        Computability.SLPInstr.algHom_eval
          (MvPolynomial.rename (finSumFinEquiv ∘ Sum.inl : Fin n → Fin (n + m)))]
      congr 1
      funext j
      exact embedInl_polyNodes prog j

/-- Append `2 * k` gates computing `γ.polyNodes (baseIdx i) - X (varIdx i) - C (c i)` for
each `i : Fin k`. -/
private theorem appendSubVarSubConst {K : Type*} [CommRing K] {N L : ℕ}
    (γ : StraightLineProgram K N L) :
    ∀ {k : ℕ} (baseIdx : Fin k → Fin (N + L)) (varIdx : Fin k → Fin N) (c : Fin k → K),
      ∃ (γ' : StraightLineProgram K N (L + 2 * k)) (outIdx : Fin k → Fin (N + (L + 2 * k))),
        (∀ idx : Fin (N + L), γ'.polyNodes ⟨idx.val, by omega⟩ = γ.polyNodes idx) ∧
        ∀ i : Fin k, γ'.polyNodes (outIdx i) =
          γ.polyNodes (baseIdx i) - MvPolynomial.X (varIdx i) - MvPolynomial.C (c i)
  | 0, _, _, _ => ⟨γ, Fin.elim0, fun _ ↦ rfl, fun i ↦ Fin.elim0 i⟩
  | k + 1, baseIdx, varIdx, c => by
    obtain ⟨γ₁, outIdx₁, hpres₁, hout₁⟩ :=
      appendSubVarSubConst γ (fun i ↦ baseIdx i.castSucc) (fun i ↦ varIdx i.castSucc)
        (fun i ↦ c i.castSucc)
    let bLast : Fin (N + (L + 2 * k)) := ⟨(baseIdx (Fin.last k)).val, by omega⟩
    let vLast : Fin (N + (L + 2 * k)) :=
      Computability.StraightLineProgram.varIdx (L + 2 * k) (varIdx (Fin.last k))
    let γ₂ : StraightLineProgram K N (L + 2 * k + 1) :=
      γ₁.snoc (Computability.SLPInstr.binaryOp .sub bLast vLast)
    let diffIdx : Fin (N + (L + 2 * k + 1)) :=
      Computability.StraightLineProgram.lastIdx N (L + 2 * k)
    let γ₃ : StraightLineProgram K N (L + 2 * (k + 1)) :=
      γ₂.snoc (Computability.SLPInstr.scalarOp .add (-(c (Fin.last k))) diffIdx)
    let lastOut : Fin (N + (L + 2 * (k + 1))) :=
      Computability.StraightLineProgram.lastIdx N (L + 2 * k + 1)
    let outIdx : Fin (k + 1) → Fin (N + (L + 2 * (k + 1))) :=
      Fin.lastCases lastOut (fun i ↦ ⟨(outIdx₁ i).val, by omega⟩)
    have hpres₂₃ : ∀ idx : Fin (N + (L + 2 * k)),
        γ₃.polyNodes ⟨idx.val, by omega⟩ = γ₁.polyNodes idx := fun idx ↦
      (γ₂.polyNodes_snoc_castLE _ ⟨idx.val, by omega⟩).trans (γ₁.polyNodes_snoc_castLE _ idx)
    refine ⟨γ₃, outIdx, fun idx ↦ (hpres₂₃ ⟨idx.val, by omega⟩).trans (hpres₁ idx), ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [outIdx, Fin.lastCases_last]
      rw [Computability.StraightLineProgram.polyNodes_snoc_last,
        Computability.SLPInstr.eval_scalarOp, Computability.ArithOp.eval_add]
      have hdiff : γ₂.polyNodes diffIdx =
          γ.polyNodes (baseIdx (Fin.last k)) - MvPolynomial.X (varIdx (Fin.last k)) := by
        rw [Computability.StraightLineProgram.polyNodes_snoc_last,
          Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_sub,
          hpres₁ (baseIdx (Fin.last k)), γ₁.polyNodes_varIdx]
      rw [hdiff]
      change MvPolynomial.C (-(c (Fin.last k))) +
        (γ.polyNodes (baseIdx (Fin.last k)) - MvPolynomial.X (varIdx (Fin.last k))) = _
      rw [map_neg]
      ring
    · intro i'
      simp only [outIdx, Fin.lastCases_castSucc]
      exact (hpres₂₃ (outIdx₁ i')).trans (hout₁ i')

/-- **Concrete $(L_1 + 2 n)$-gate SLP for the shifted representation system**: given a
straight-line program `γ₁` of length `L₁` computing `g : Fin n → MvPolynomial (Fin n) K` and
any base point `α : Fin n → K`, there exists a straight-line program `γP` of length `L₁ + 2 * n`
in `n + n` variables computing the renamed shifted system
`fun i ↦ MvPolynomial.rename Sum.inl (g i) - MvPolynomial.X (Sum.inr i) - C (eval α (g i))`
(definitionally `shiftedPolySystem g α` in `Representation.lean`). -/
theorem exists_slp_shiftedSystem_of_slp {K : Type*} [CommRing K] {n L₁ : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K)
    (γ₁ : StraightLineProgram K n L₁) (hγ₁ : γ₁.ComputesFamily g) :
    ∃ γP : StraightLineProgram K (n + n) (L₁ + 2 * n),
      γP.ComputesFamily
        (systemPolyRename fun i ↦
          MvPolynomial.rename Sum.inl (g i) - MvPolynomial.X (Sum.inr i) -
            MvPolynomial.C (MvPolynomial.eval α (g i))) := by
  have hex : ∀ i : Fin n, ∃ idx : Fin (n + L₁), γ₁.polyNodes idx = g i :=
    fun i ↦ (γ₁.computesPoly_iff (g i)).mp ((γ₁.computesFamily_iff g).mp hγ₁ i)
  let gIdx : Fin n → Fin (n + L₁) := fun i ↦ Classical.choose (hex i)
  have hgIdx : ∀ i : Fin n, γ₁.polyNodes (gIdx i) = g i := fun i ↦ Classical.choose_spec (hex i)
  let γ₀ : StraightLineProgram K (n + n) L₁ := embedInl (m := n) γ₁
  let baseIdx : Fin n → Fin (n + n + L₁) := fun i ↦ embedInlIdx n n L₁ (gIdx i)
  obtain ⟨γP, outIdx, _, hout⟩ :=
    appendSubVarSubConst γ₀ baseIdx (fun i ↦ finSumFinEquiv (Sum.inr i))
      (fun i ↦ MvPolynomial.eval α (g i))
  refine ⟨γP, (γP.computesFamily_iff _).mpr fun i ↦ (γP.computesPoly_iff _).mpr ⟨outIdx i, ?_⟩⟩
  rw [hout i]
  have hbase : γ₀.polyNodes (baseIdx i) =
      MvPolynomial.rename finSumFinEquiv (MvPolynomial.rename Sum.inl (g i)) := by
    rw [embedInl_polyNodes, hgIdx i, MvPolynomial.rename_rename]
  rw [hbase, systemPolyRename_apply, map_sub, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C]

/-- **Concrete $O(n L_1 + n^4)$ Newton–Hensel step SLP for the shifted representation system**:
combining `exists_slp_shiftedSystem_of_slp` with `exists_slp_newtonHenselStep` produces a
division-free straight-line program of length `L' ≤ 22 * (n * L₁ + n ^ 4)` computing the
Jacobian determinant and adjugate-residual product of the shifted representation system. -/
theorem exists_slp_newtonHenselStep_shiftedSystem {K : Type*} [Field K] [CharZero K] {n L₁ : ℕ}
    (hn : 0 < n) (g : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K)
    (γ₁ : StraightLineProgram K n L₁) (hγ₁ : γ₁.ComputesFamily g) :
    let Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) K :=
      fun i ↦ MvPolynomial.rename Sum.inl (g i) - MvPolynomial.X (Sum.inr i) -
        MvPolynomial.C (MvPolynomial.eval α (g i))
    ∃ (L' : ℕ) (_ : L' ≤ 22 * (n * L₁ + n ^ 4))
      (γ' : StraightLineProgram K (n + n) L') (detIdx : Fin (n + n + L'))
      (adjMulIdx : Fin n → Fin (n + n + L')),
      γ'.polyNodes detIdx = MvPolynomial.rename finSumFinEquiv (polyJacobianX Q).det ∧
      ∀ i : Fin n, γ'.polyNodes (adjMulIdx i) =
        MvPolynomial.rename finSumFinEquiv (((polyJacobianX Q).adjugate *ᵥ Q) i) := by
  intro Q
  obtain ⟨γP, hγP⟩ := exists_slp_shiftedSystem_of_slp g α γ₁ hγ₁
  obtain ⟨L', hL'_exact, _, γ', detIdx, adjMulIdx, hdet, hadj⟩ :=
    exists_slp_newtonHenselStep hn Q γP hγP
  have hL'_22 : L' ≤ 22 * (n * L₁ + n ^ 4) := by
    have h1 : 1 ≤ n := hn
    have h2 : n ≤ n ^ 2 := by nlinarith
    have h3 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have hL₁_le : L₁ ≤ n * L₁ := Nat.le_mul_of_pos_left L₁ hn
    nlinarith
  exact ⟨L', hL'_22, γ', detIdx, adjMulIdx, hdet, hadj⟩

/-- The point $\alpha$ is a root at $\mathbf{u} = \mathbf{0}$ of the shifted representation
system $\mathcal{Q} = (g_1 - u_1 - g_1(\alpha), \dots, g_n - u_n - g_n(\alpha))$. -/
theorem evalAtZeroU_shiftedSystem {K : Type*} [CommRing K] {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K) (i : Fin n) :
    evalAtZeroU (MvPolynomial.rename Sum.inl (g i) - MvPolynomial.X (Sum.inr i) -
      MvPolynomial.C (MvPolynomial.eval α (g i))) α = 0 := by
  rw [evalAtZeroU_eq_eval_specZeroU, specZeroU_sub, specZeroU_sub, specZeroU_X_inr, specZeroU_C,
    specZeroU_def, MvPolynomial.aeval_rename]
  have hcomp : (Sum.elim MvPolynomial.X (0 : Fin n → MvPolynomial (Fin n) K) ∘ Sum.inl) =
      MvPolynomial.X := funext fun _ ↦ rfl
  rw [hcomp, MvPolynomial.aeval_X_left, AlgHom.id_apply, sub_zero, map_sub, MvPolynomial.eval_C,
    sub_self]

/-- **Evaluated concrete $O(n L_1 + n^4)$ Newton–Hensel step SLP for the shifted representation
system**: combining `exists_slp_newtonHenselStep_shiftedSystem` with `eval_slp_newtonHenselStep`,
`newtonLiftSeq_succ_eq_slp_eval`, and `liftingCircuitTruncatedCost_le_mul` produces a concrete
division-free straight-line program `γ'` of length `L' ≤ 22 * (n * L₁ + n ^ 4)` satisfying the
$22 \cdot \mathrm{liftingStepCost}$ and $22 \cdot \mathrm{liftingTruncatedCost}$ bounds
together with direct power-series evaluation and `newtonLiftSeq` step realization for the
shifted representation system. -/
theorem exists_slp_newtonHenselStep_shiftedSystem_eval {K : Type*} [Field K] [CharZero K]
    {n L₁ : ℕ} (hn : 0 < n) (g : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K)
    (γ₁ : StraightLineProgram K n L₁) (hγ₁ : γ₁.ComputesFamily g)
    (hdet0 : IsUnit (jacobianXAtZero (fun i ↦ MvPolynomial.rename Sum.inl (g i) -
      MvPolynomial.X (Sum.inr i) - MvPolynomial.C (MvPolynomial.eval α (g i))) α).det)
    (model : SeriesMulCostModel) :
    let Q : Fin n → MvPolynomial (Fin n ⊕ Fin n) K :=
      fun i ↦ MvPolynomial.rename Sum.inl (g i) - MvPolynomial.X (Sum.inr i) -
        MvPolynomial.C (MvPolynomial.eval α (g i))
    ∃ (L' : ℕ) (_ : L' ≤ 22 * (n * L₁ + n ^ 4))
      (γ' : StraightLineProgram K (n + n) L') (detIdx : Fin (n + n + L'))
      (adjMulIdx : Fin n → Fin (n + n + L')),
      (∀ k : ℕ, L' * model.M (2 ^ (k + 1)) n ≤ 22 * liftingStepCost n L₁ n model.M k) ∧
      (∀ δ : ℕ, liftingCircuitTruncatedCost L' n model.M δ ≤
        22 * liftingTruncatedCost n L₁ n model.M δ) ∧
      (∀ w : Fin n → MvPowerSeries (Fin n) K,
        γ'.evalNodes (seriesInputVec w) detIdx = (jacobianXSeries Q w).det ∧
        (∀ i : Fin n, γ'.evalNodes (seriesInputVec w) (adjMulIdx i) =
          ((jacobianXSeries Q w).adjugate *ᵥ evalSeriesVec Q w) i) ∧
        (∀ (hUnit : IsUnit (jacobianXSeries Q w).det) (i : Fin n),
          newtonHenselStep Q w i =
            w i - ((hUnit.unit⁻¹ : (MvPowerSeries (Fin n) K)ˣ) : MvPowerSeries (Fin n) K) *
              γ'.evalNodes (seriesInputVec w) (adjMulIdx i))) ∧
      (∀ k : ℕ, IsUnit (jacobianXSeries Q (newtonLiftSeq Q α k)).det) ∧
      (∀ (k : ℕ) (i : Fin n),
        let hUnit : IsUnit (jacobianXSeries Q (newtonLiftSeq Q α k)).det :=
          isUnit_det_jacobianXSeries_newtonLiftSeq (evalAtZeroU_shiftedSystem g α) hdet0 k
        newtonLiftSeq Q α (k + 1) i =
          newtonLiftSeq Q α k i -
            ((hUnit.unit⁻¹ : (MvPowerSeries (Fin n) K)ˣ) : MvPowerSeries (Fin n) K) *
              γ'.evalNodes (seriesInputVec (newtonLiftSeq Q α k)) (adjMulIdx i)) := by
  intro Q
  obtain ⟨L', hL'_22, γ', detIdx, adjMulIdx, hdet, hadj⟩ :=
    exists_slp_newtonHenselStep_shiftedSystem hn g α γ₁ hγ₁
  have hQ_pt : ∀ j : Fin n, MvPolynomial.map (algebraMap K K) (Q j) = Q j :=
    fun j ↦ MvPolynomial.map_id (Q j)
  have hQ_map : (fun j : Fin n ↦ MvPolynomial.map (algebraMap K K) (Q j)) = Q :=
    funext hQ_pt
  have hrootE : ∀ j : Fin n,
      evalAtZeroU (MvPolynomial.map (algebraMap K K) (Q j)) α = 0 := by
    intro j
    rw [hQ_pt j]
    exact evalAtZeroU_shiftedSystem g α j
  have hdet0E : IsUnit (jacobianXAtZero
      (fun j ↦ MvPolynomial.map (algebraMap K K) (Q j)) α).det := by
    rwa [hQ_map]
  refine ⟨L', hL'_22, γ', detIdx, adjMulIdx, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [liftingStepCost_def, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hL'_22
  · intro δ
    exact liftingCircuitTruncatedCost_le_mul hL'_22 model.M δ
  · intro w
    have heval := eval_slp_newtonHenselStep (E := K) Q γ' detIdx adjMulIdx hdet hadj w
    dsimp only at heval
    rwa [hQ_map] at heval
  · intro k
    exact isUnit_det_jacobianXSeries_newtonLiftSeq (evalAtZeroU_shiftedSystem g α) hdet0 k
  · intro k i
    have hsucc := newtonLiftSeq_succ_eq_slp_eval (E := K) Q α hrootE hdet0E
      γ' detIdx adjMulIdx hdet hadj k i
    dsimp only at hsucc
    simpa only [hQ_map] using hsucc

end ShiftedSystemSLP

/-! ### 4. Circuit-Grounded Proposition 2.1 -/

section Proposition2_1Circuit

/-- **Circuit-Grounded Proposition 2.1 (`main.tex:281–298`)**:
given a polynomial system $P \in K[\mathbf{x}, \mathbf{u}]^n$ ($n > 0$) over a characteristic-zero
field $K$ computed by a concrete straight-line program `γ : StraightLineProgram K (n + m) L`, a
field extension $E / K$ (in particular $E = \overline{K}$), a root $\alpha \in E^n$ of
$P_E(\mathbf{x}, \mathbf{0}) = \mathbf{0}$ with full Jacobian rank $n$, and a series
multiplication cost model `model : SeriesMulCostModel` that is at least linear for positive
parameter counts $m' > 0$:
1. There exists a unique formal power series solution $\mathbf{v} \in E[[\mathbf{u}]]^n$ with
   $\mathbf{v}(\mathbf{0}) = \alpha$ and $P_E(\mathbf{v}, \mathbf{u}) = \mathbf{0}$.
2. For every precision $\delta \in \mathbb{N}$, `liftingAlg P_E α δ` equals
   `MvPowerSeries.truncTotal (δ + 1)` of $\mathbf{v}$, and `liftingAlgRaw P_E α δ` agrees with
   $\mathbf{v}$ on `MvPowerSeries.truncTotal δ`.
3. There exists a concrete division-free straight-line program `γ'` of length
   $L' \le 12 (n L + n^4)$ (hence $L' \cdot \mathcal{M}(2^{k+1}, m) \le
   12 \cdot \mathrm{liftingStepCost}(n, L, m, \mathcal{M}, k)$ at every step $k$,
   $\mathrm{liftingCircuitTruncatedCost}(L', m, \mathcal{M}, \delta) \le
   12 \cdot \mathrm{liftingTruncatedCost}(n, L, m, \mathcal{M}, \delta)$ for all $\delta$, and
   for $m > 0$ the $\le 24 B (\lfloor \log_2 B \rfloor + 2)$ and `IsSoftONat` bounds) computing
   $\det \mathrm{Jac}_{\mathbf{x}}(P_E)(\mathbf{w}, \mathbf{u})$ and
   $\mathrm{adj}(\mathrm{Jac}_{\mathbf{x}}(P_E)(\mathbf{w}, \mathbf{u})) \cdot
   P_E(\mathbf{w}, \mathbf{u})$ for every $\mathbf{w} \in E[[\mathbf{u}]]^n$, and realizing
   `newtonHenselStep P_E w` via `γ'` plus one scalar power-series inversion whenever the Jacobian
   determinant at $\mathbf{w}$ is a unit.
4. `liftingTruncatedCost` lies in $\tilde{O}((n' L' + n'^4) \mathcal{M}(\max(1, \delta), m'))$
   uniformly over all $(n', L', m', \delta)$ with $m' > 0$.
5. `liftingCircuitTruncatedCost` lies in
   $\tilde{O}((n' L' + n'^4) \mathcal{M}(\max(1, \delta), m'))$ uniformly over all
   $(n', L', L_{\mathrm{step}}, m', \delta)$ with $L_{\mathrm{step}} \le 12 (n' L' + n'^4)$
   and $m' > 0$. -/
theorem proposition_2_1_circuit {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    {n m L : ℕ} (hn : 0 < n) (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (γ : StraightLineProgram K (n + m) L) (hγ : γ.ComputesFamily (systemPolyRename P))
    (α : Fin n → E)
    (hroot : ∀ i : Fin n, evalAtZeroU (MvPolynomial.map (algebraMap K E) (P i)) α = 0)
    (hrank : (jacobianXAtZero (fun i ↦ MvPolynomial.map (algebraMap K E) (P i)) α).rank = n)
    (model : SeriesMulCostModel) (hlin : ∀ d m' : ℕ, 0 < m' → d ≤ model.M d m') :
    let P_E : Fin n → MvPolynomial (Fin n ⊕ Fin m) E :=
      fun i ↦ MvPolynomial.map (algebraMap K E) (P i)
    (∃! v : Fin n → MvPowerSeries (Fin m) E,
      (∀ i, MvPowerSeries.constantCoeff (v i) = α i) ∧
        (∀ i, evalSeries (P_E i) v = 0)) ∧
      (∀ (δ : ℕ) (i : Fin n),
        liftingAlg P_E α δ i = MvPowerSeries.truncTotal (δ + 1) (newtonPowerSeriesSol P_E α i) ∧
        MvPowerSeries.truncTotal δ (liftingAlgRaw P_E α δ i) =
          MvPowerSeries.truncTotal δ (newtonPowerSeriesSol P_E α i)) ∧
      (∃ (L' : ℕ) (_ : L' ≤ 12 * (n * L + n ^ 4))
        (γ' : StraightLineProgram K (n + m) L') (detIdx : Fin (n + m + L'))
        (adjMulIdx : Fin n → Fin (n + m + L')),
        (∀ k : ℕ, L' * model.M (2 ^ (k + 1)) m ≤ 12 * liftingStepCost n L m model.M k) ∧
        (∀ δ : ℕ, liftingCircuitTruncatedCost L' m model.M δ ≤
          12 * liftingTruncatedCost n L m model.M δ) ∧
        (0 < m →
          (∀ δ : ℕ,
            let B := (n * L + n ^ 4) * model.M (max 1 δ) m
            liftingCircuitTruncatedCost L' m model.M δ ≤ 24 * B * (Nat.log 2 B + 2)) ∧
          IsSoftONat
            (fun δ : ℕ ↦ liftingCircuitTruncatedCost L' m model.M δ)
            (fun δ : ℕ ↦ (n * L + n ^ 4) * model.M (max 1 δ) m)) ∧
        ∀ w : Fin n → MvPowerSeries (Fin m) E,
          γ'.evalNodes (seriesInputVec w) detIdx = (jacobianXSeries P_E w).det ∧
          (∀ i : Fin n, γ'.evalNodes (seriesInputVec w) (adjMulIdx i) =
            ((jacobianXSeries P_E w).adjugate *ᵥ evalSeriesVec P_E w) i) ∧
          (∀ (hUnit : IsUnit (jacobianXSeries P_E w).det) (i : Fin n),
            newtonHenselStep P_E w i =
              w i - ((hUnit.unit⁻¹ : (MvPowerSeries (Fin m) E)ˣ) : MvPowerSeries (Fin m) E) *
                γ'.evalNodes (seriesInputVec w) (adjMulIdx i))) ∧
      IsSoftONat
        (fun p : ℕ × ℕ × ℕ+ × ℕ ↦ liftingTruncatedCost p.1 p.2.1 p.2.2.1.val model.M p.2.2.2)
        (fun p : ℕ × ℕ × ℕ+ × ℕ ↦
          (p.1 * p.2.1 + p.1 ^ 4) * model.M (max 1 p.2.2.2) p.2.2.1.val) ∧
      IsSoftONat
        (fun p : { q : ℕ × ℕ × ℕ × ℕ+ × ℕ // q.2.2.1 ≤ 12 * (q.1 * q.2.1 + q.1 ^ 4) } ↦
          liftingCircuitTruncatedCost p.1.2.2.1 p.1.2.2.2.1.val model.M p.1.2.2.2.2)
        (fun p : { q : ℕ × ℕ × ℕ × ℕ+ × ℕ // q.2.2.1 ≤ 12 * (q.1 * q.2.1 + q.1 ^ 4) } ↦
          (p.1.1 * p.1.2.1 + p.1.1 ^ 4) * model.M (max 1 p.1.2.2.2.2) p.1.2.2.2.1.val) := by
  intro P_E
  obtain ⟨huniq, htrunc, hsoft⟩ := proposition_2_1 P α hroot hrank model hlin
  obtain ⟨L', _, hL'_12, γ', detIdx, adjMulIdx, hdet, hadj⟩ :=
    exists_slp_newtonHenselStep hn P γ hγ
  have hlog : 0 < m →
      (∀ δ : ℕ,
        let B := (n * L + n ^ 4) * model.M (max 1 δ) m
        liftingCircuitTruncatedCost L' m model.M δ ≤ 24 * B * (Nat.log 2 B + 2)) ∧
      IsSoftONat
        (fun δ : ℕ ↦ liftingCircuitTruncatedCost L' m model.M δ)
        (fun δ : ℕ ↦ (n * L + n ^ 4) * model.M (max 1 δ) m) := by
    intro hm
    have hbound : ∀ δ : ℕ,
        let B := (n * L + n ^ 4) * model.M (max 1 δ) m
        liftingCircuitTruncatedCost L' m model.M δ ≤ 24 * B * (Nat.log 2 B + 2) := fun δ ↦ by
      simpa using liftingCircuitTruncatedCost_le_mul_log hL'_12 model.M δ hm
        (model.mono_deg m) hlin
    refine ⟨hbound, ?_⟩
    rw [isSoftONat_def]
    exact ⟨24, 1, by positivity, fun δ ↦ by simpa only [pow_one] using hbound δ⟩
  refine ⟨huniq, htrunc,
    ⟨L', hL'_12, γ', detIdx, adjMulIdx,
      fun k ↦ mul_le_twelve_mul_liftingStepCost hL'_12 model.M k,
      fun δ ↦ liftingCircuitTruncatedCost_le_mul hL'_12 model.M δ,
      hlog,
      fun w ↦ eval_slp_newtonHenselStep P γ' detIdx adjMulIdx hdet hadj w⟩,
    hsoft,
    isSoftONat_liftingCircuitTruncatedCost 12 (by positivity) model.M
      (fun m' {_ _} hd ↦ model.mono_deg m' hd) hlin⟩

end Proposition2_1Circuit

end Papers.arxiv_2504_21708
