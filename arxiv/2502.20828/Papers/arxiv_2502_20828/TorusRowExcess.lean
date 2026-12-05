module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Nagel, "On the $L_2$-discrepancy of
   Latin hypercubes", arXiv:2502.20828, https://arxiv.org/abs/2502.20828v1, DOI:
   https://doi.org/10.1007/s00605-025-02065-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20828.EnergyTriple

/-!
# Torus Rows and Row-Sum Excess Decomposition

Row indexing and row subsets $R \subseteq G$ on the $d$-dimensional discretized torus
$G = \frac{1}{M} \{0, 1, \dots, M-1\}^d$, the row linear forms $g_R(w, r)$, and the quadratic
row-sum excess decomposition
$\varepsilon_{\mathcal{T}}(w) - \varepsilon_{\mathcal{T}}(w_r) =
\sum_R g_R(w, r)\bigl(\sum_{\mathbf{x} \in R} w(\mathbf{x}) - r\bigr)$.

## Main declarations

* `Papers.arxiv_2502_20828.TorusRow`, `Papers.arxiv_2502_20828.torusRowCoordPoint`,
  `Papers.arxiv_2502_20828.torusRowSet`, `Papers.arxiv_2502_20828.torusRowOf`:
  row indices, point parameterizations, and cardinality/summation lemmas on the discretized torus.
* `Papers.arxiv_2502_20828.gammaCoeff`, `Papers.arxiv_2502_20828.alphaRowPoint`,
  `Papers.arxiv_2502_20828.alphaRowConst`, `Papers.arxiv_2502_20828.rowLinearForm`:
  subset-pair coefficients and row linear forms $g_R(w, r)$.
* `Papers.arxiv_2502_20828.excessEnergy_sub_constRowWeight_eq`,
  `Papers.arxiv_2502_20828.excessEnergy_eq_constRowWeight_of_rowSum`:
  exact row-sum excess identity and constant-row-sum rigidity.

## Source correspondence

* `sn-article.tex` (`arXiv:2502.20828v1`, Section 2):
  `\label{thm:expression_for_excess}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_20828

/-! ### 1. Torus Rows and Row-Sum Excess Decomposition -/

private lemma sum_pi_prod {d M : ℕ} (f : Fin d → Fin M → ℝ) :
    (∑ m : Fin d → Fin M, ∏ k : Fin d, f k (m k)) = ∏ k : Fin d, ∑ i : Fin M, f k i :=
  (Fintype.prod_sum fun k i ↦ f k i).symm

private lemma sum_energyEta_eq {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ m : Fin M, energyEta etp ((m : ℝ) / (M : ℝ)) = energyRowSum etp M := by
  simpa [energyEta_apply] using hetp.colSum_eq hM ⟨0, hM⟩

/-- Index of a row $R$ of the $d$-dimensional discretized torus $G$, specified by a coordinate
direction $k \in \mathrm{Fin}\ d$ and transverse coordinates in $\mathrm{Fin}\ M$ for
$i \neq k$. -/
abbrev TorusRow (d M : ℕ) : Type := Σ k : Fin d, ({i : Fin d // i ≠ k} → Fin M)

/-- The point of $\mathrm{Fin}\ d \to \mathrm{Fin}\ M$ on row `R` with $R.1$-st coordinate `t`. -/
def torusRowCoordPoint {d M : ℕ} (R : TorusRow d M) (t : Fin M) : Fin d → Fin M :=
  fun i ↦ if h : i = R.1 then t else R.2 ⟨i, h⟩
theorem torusRowCoordPoint_def {d M : ℕ} (R : TorusRow d M) (t : Fin M) :
    torusRowCoordPoint R t = fun i ↦ if h : i = R.1 then t else R.2 ⟨i, h⟩ := rfl
@[simp, grind =] theorem torusRowCoordPoint_apply {d M : ℕ} (R : TorusRow d M)
    (t : Fin M) (i : Fin d) :
    torusRowCoordPoint R t i = if h : i = R.1 then t else R.2 ⟨i, h⟩ := rfl

/-- `torusRowCoordPoint R` is injective in `t : Fin M`. -/
theorem torusRowCoordPoint_injective {d M : ℕ} (R : TorusRow d M) :
    Function.Injective (torusRowCoordPoint R) := by
  intro t₁ t₂ h; simpa using congrFun h R.1
@[simp] theorem torusRowCoordPoint_inj {d M : ℕ} (R : TorusRow d M) {t₁ t₂ : Fin M} :
    torusRowCoordPoint R t₁ = torusRowCoordPoint R t₂ ↔ t₁ = t₂ :=
  (torusRowCoordPoint_injective R).eq_iff

/-- The finite subset $R \subseteq G$ of $M$ torus points lying on row `R`. -/
noncomputable def torusRowSet {d M : ℕ} (R : TorusRow d M) : Finset (Fin d → ℝ) := by
  classical exact Finset.univ.image (fun t : Fin M ↦ torusPoint M (torusRowCoordPoint R t))
@[simp, grind =] theorem mem_torusRowSet {d M : ℕ} {R : TorusRow d M} {x : Fin d → ℝ} :
    x ∈ torusRowSet R ↔ ∃ t : Fin M, torusPoint M (torusRowCoordPoint R t) = x := by
  classical simp [torusRowSet]

/-- Every row `torusRowSet R` is a subset of `discretizedTorus d M`. -/
theorem torusRowSet_subset_discretizedTorus {d M : ℕ} (R : TorusRow d M) :
    torusRowSet R ⊆ discretizedTorus d M := by
  intro x hx; rcases mem_torusRowSet.mp hx with ⟨t, rfl⟩; exact mem_discretizedTorus.mpr ⟨_, rfl⟩

/-- For $M \ge 1$, every row `torusRowSet R` has cardinality $M$. -/
theorem card_torusRowSet {d M : ℕ} (hM : 1 ≤ M) (R : TorusRow d M) :
    (torusRowSet R).card = M := by
  classical
  have hinj : Function.Injective (fun t : Fin M ↦ torusPoint M (torusRowCoordPoint R t)) :=
    (torusPoint_injective hM).comp (torusRowCoordPoint_injective R)
  rw [torusRowSet, Finset.card_image_of_injective _ hinj]; simp

/-- Summing a function over `torusRowSet R` agrees with summing over $t \in \mathrm{Fin}\ M$. -/
theorem sum_torusRowSet {d M : ℕ} (hM : 1 ≤ M) {α : Type*} [AddCommMonoid α]
    (R : TorusRow d M) (w : (Fin d → ℝ) → α) :
    ∑ x ∈ torusRowSet R, w x = ∑ t : Fin M, w (torusPoint M (torusRowCoordPoint R t)) := by
  classical rw [torusRowSet, Finset.sum_image]
  exact fun t₁ _ t₂ _ h ↦ torusRowCoordPoint_injective R (torusPoint_injective hM h)

/-- The unique $k$-row $R_k(m)$ containing the grid point `m : Fin d → Fin M`. -/
def torusRowOf {d M : ℕ} (k : Fin d) (m : Fin d → Fin M) : TorusRow d M := ⟨k, fun i ↦ m i.1⟩
theorem torusRowOf_def {d M : ℕ} (k : Fin d) (m : Fin d → Fin M) :
    torusRowOf k m = ⟨k, fun i ↦ m i.1⟩ := rfl
@[simp, grind =] theorem torusRowOf_fst {d M : ℕ} (k : Fin d) (m : Fin d → Fin M) :
    (torusRowOf k m).1 = k := rfl
@[simp, grind =] theorem torusRowOf_snd {d M : ℕ} (k : Fin d) (m : Fin d → Fin M)
    (i : {i : Fin d // i ≠ k}) : (torusRowOf k m).2 i = m i.1 := rfl

private lemma torusRowOf_torusRowCoordPoint {d M : ℕ} (k : Fin d)
    (r : {i : Fin d // i ≠ k} → Fin M) (t : Fin M) :
    torusRowOf k (torusRowCoordPoint ⟨k, r⟩ t) = ⟨k, r⟩ := by
  refine Sigma.ext rfl (heq_of_eq (funext fun ⟨i, hi⟩ ↦ ?_))
  simp only [torusRowOf_fst] at hi; simp [torusRowOf_snd, torusRowCoordPoint_apply, hi]

private def torusRowEquiv (d M : ℕ) : TorusRow d M × Fin M ≃ Fin d × (Fin d → Fin M) where
  toFun p := (p.1.1, torusRowCoordPoint p.1 p.2)
  invFun q := (torusRowOf q.1 q.2, q.2 q.1)
  left_inv p := by
    rcases p with ⟨⟨k, r⟩, t⟩
    exact Prod.ext (torusRowOf_torusRowCoordPoint k r t) (by simp [torusRowCoordPoint])
  right_inv q := by
    rcases q with ⟨k, m⟩; refine Prod.ext rfl (funext fun i ↦ ?_)
    by_cases h : i = k <;> simp [torusRowCoordPoint, torusRowOf, h]

private lemma sum_torusRow_mul_eq {d M : ℕ} (F : TorusRow d M → (Fin d → Fin M) → ℝ) :
    (∑ R : TorusRow d M, ∑ t : Fin M, F R (torusRowCoordPoint R t)) =
      ∑ m : Fin d → Fin M, ∑ k : Fin d, F (torusRowOf k m) m := by
  rw [← Fintype.sum_prod_type' (f := fun R t ↦ F R (torusRowCoordPoint R t))]
  refine (Fintype.sum_equiv (torusRowEquiv d M) _
    (fun q : Fin d × (Fin d → Fin M) ↦ F (torusRowOf q.1 q.2) q.2) fun ⟨⟨k, r⟩, t⟩ ↦ ?_).trans ?_
  · simp [torusRowEquiv, torusRowOf_torusRowCoordPoint]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]

private lemma sum_torusRow_eq {d M : ℕ} (F : TorusRow d M → ℝ) :
    (M : ℝ) * ∑ R : TorusRow d M, F R =
      ∑ m : Fin d → Fin M, ∑ k : Fin d, F (torusRowOf k m) := by
  have h := sum_torusRow_mul_eq (d := d) (M := M) (fun R _ ↦ F R)
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at h
  exact h

/-- Subset-pair weight coefficient $\gamma(P, Q)$ in the excess expansion. -/
def gammaCoeff {d : ℕ} (P Q : Finset (Fin d)) : ℝ :=
  if P = ∅ ∧ Q = ∅ then 2
  else if P = Finset.univ ∧ Q = Finset.univ then 0
  else if P ≠ ∅ ∧ Q = ∅ then 0
  else if P = ∅ ∧ Q ≠ ∅ then 0
  else -2 * (-1 : ℝ) ^ (P.card + Q.card)
theorem gammaCoeff_def {d : ℕ} (P Q : Finset (Fin d)) :
    gammaCoeff P Q =
      if P = ∅ ∧ Q = ∅ then 2
      else if P = Finset.univ ∧ Q = Finset.univ then 0
      else if P ≠ ∅ ∧ Q = ∅ then 0
      else if P = ∅ ∧ Q ≠ ∅ then 0
      else -2 * (-1 : ℝ) ^ (P.card + Q.card) := rfl

private lemma gammaCoeff_symm {d : ℕ} (P Q : Finset (Fin d)) :
    gammaCoeff P Q = gammaCoeff Q P := by
  simp only [gammaCoeff_def, add_comm P.card Q.card]
  by_cases hP0 : P = ∅ <;> by_cases hQ0 : Q = ∅ <;>
    by_cases hPu : P = Finset.univ <;> by_cases hQu : Q = Finset.univ <;>
    simp [hP0, hQ0, hPu, hQu]

/-- Coefficient $\alpha_R^{\mathbf{x}}$ of $w(\mathbf{x})$ in the row linear form $g_R(w, r)$. -/
noncomputable def alphaRowPoint (etp : ℝ → ℝ → ℝ) {d M : ℕ} (x : Fin d → ℝ)
    (R : TorusRow d M) : ℝ :=
  ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d),
    if hQ : R.1 ∉ Q then
      gammaCoeff P Q / (2 * (d : ℝ) - (P.card : ℝ) - (Q.card : ℝ)) *
        energyEta etp 0 ^ (d - (P ∪ Q).card) * (∏ ℓ ∈ P \ Q, energyEta etp (x ℓ)) *
        (∏ ℓ ∈ (Q \ P).attach,
          energyEta etp
            (torusCoord M (R.2 ⟨ℓ.1, fun h ↦ hQ (h ▸ (Finset.mem_sdiff.mp ℓ.2).1)⟩))) *
        (∏ ℓ ∈ (P ∩ Q).attach,
          etp (x ℓ.1)
            (torusCoord M (R.2 ⟨ℓ.1, fun h ↦ hQ (h ▸ (Finset.mem_inter.mp ℓ.2).2)⟩)))
    else 0

/-- Coefficient $\alpha_R^r$ of $r$ in the row linear form $g_R(w, r)$. -/
noncomputable def alphaRowConst (etp : ℝ → ℝ → ℝ) {d M : ℕ} (R : TorusRow d M) : ℝ :=
  ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d),
    if hQ : Q ≠ Finset.univ ∧ R.1 ∉ P \ Q then
      (M : ℝ) ^ (d - 1) / ((d : ℝ) - ((P \ Q).card : ℝ)) *
        (((d : ℝ) - (Q.card : ℝ)) / (2 * (d : ℝ) - (P.card : ℝ) - (Q.card : ℝ))) *
        (energyRowSum etp M / (M : ℝ)) ^ Q.card * gammaCoeff P Q *
        energyEta etp 0 ^ (d - (P ∪ Q).card) *
        (∏ ℓ ∈ (P \ Q).attach,
          energyEta etp (torusCoord M (R.2 ⟨ℓ.1, fun h ↦ hQ.2 (h ▸ ℓ.2)⟩)))
    else 0

/-- Row linear form $g_R(w, r) := \sum_{\mathbf{x} \in G} \alpha_R^{\mathbf{x}} w(\mathbf{x}) +
\alpha_R^r r$. -/
noncomputable def rowLinearForm (etp : ℝ → ℝ → ℝ) (d M : ℕ) (R : TorusRow d M)
    (w : (Fin d → ℝ) → ℝ) (r : ℝ) : ℝ :=
  (∑ x ∈ discretizedTorus d M, alphaRowPoint etp x R * w x) + alphaRowConst etp R * r
theorem rowLinearForm_def (etp : ℝ → ℝ → ℝ) (d M : ℕ) (R : TorusRow d M)
    (w : (Fin d → ℝ) → ℝ) (r : ℝ) :
    rowLinearForm etp d M R w r =
      (∑ x ∈ discretizedTorus d M, alphaRowPoint etp x R * w x) +
        alphaRowConst etp R * r := rfl

private lemma alphaRowPoint_torusRowOf (etp : ℝ → ℝ → ℝ) {d M : ℕ} (x : Fin d → ℝ)
    (k : Fin d) (m : Fin d → Fin M) :
    alphaRowPoint etp x (torusRowOf k m) =
      ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d),
        if k ∉ Q then
          gammaCoeff P Q / (2 * (d : ℝ) - (P.card : ℝ) - (Q.card : ℝ)) *
            energyEta etp 0 ^ (d - (P ∪ Q).card) * (∏ ℓ ∈ P \ Q, energyEta etp (x ℓ)) *
            (∏ ℓ ∈ Q \ P, energyEta etp (torusPoint M m ℓ)) *
            (∏ ℓ ∈ P ∩ Q, etp (x ℓ) (torusPoint M m ℓ))
        else 0 := by
  rw [alphaRowPoint]; unfold torusRowOf
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  by_cases hQ : k ∉ Q
  · simp only [eq_true hQ, ↓reduceDIte, ↓reduceIte, torusPoint_apply]
    rw [Finset.prod_attach (Q \ P) (fun ℓ ↦ energyEta etp (torusCoord M (m ℓ))),
      Finset.prod_attach (P ∩ Q) (fun ℓ ↦ etp (x ℓ) (torusCoord M (m ℓ)))]
  · simp only [eq_false hQ, ↓reduceDIte, ↓reduceIte]

private lemma alphaRowConst_torusRowOf (etp : ℝ → ℝ → ℝ) {d M : ℕ}
    (k : Fin d) (m : Fin d → Fin M) :
    alphaRowConst etp (torusRowOf k m) =
      ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d),
        if Q ≠ Finset.univ ∧ k ∉ P \ Q then
          (M : ℝ) ^ (d - 1) / ((d : ℝ) - ((P \ Q).card : ℝ)) *
            (((d : ℝ) - (Q.card : ℝ)) / (2 * (d : ℝ) - (P.card : ℝ) - (Q.card : ℝ))) *
            (energyRowSum etp M / (M : ℝ)) ^ Q.card * gammaCoeff P Q *
            energyEta etp 0 ^ (d - (P ∪ Q).card) * (∏ ℓ ∈ P \ Q, energyEta etp (torusPoint M m ℓ))
        else 0 := by
  rw [alphaRowConst]; unfold torusRowOf
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  by_cases hQ : Q ≠ Finset.univ ∧ k ∉ P \ Q
  · simp only [eq_true hQ, ↓reduceDIte, ↓reduceIte, torusPoint_apply]
    rw [Finset.prod_attach (P \ Q) (fun ℓ ↦ energyEta etp (torusCoord M (m ℓ)))]
  · simp only [eq_false hQ, ↓reduceDIte, ↓reduceIte]

private lemma finset_univ_ne_empty {d : ℕ} (hd : 2 ≤ d) :
    (Finset.univ : Finset (Fin d)) ≠ ∅ := by
  intro h; have := congrArg Finset.card h; simp at this; omega

private lemma card_univ_sdiff {d : ℕ} (S : Finset (Fin d)) :
    (Finset.univ \ S).card = d - S.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private lemma filter_univ_mem {α : Type*} [Fintype α] [DecidableEq α] (P : Finset α) :
    (Finset.univ.filter fun ℓ ↦ ℓ ∈ P) = P := by ext; simp

private lemma filter_univ_not_mem {α : Type*} [Fintype α] [DecidableEq α] (P : Finset α) :
    (Finset.univ.filter fun ℓ ↦ ℓ ∉ P) = Finset.univ \ P := by ext; simp

private lemma sum_ite_not_mem {d : ℕ} (S : Finset (Fin d)) (c : ℝ) :
    ∑ k : Fin d, (if k ∉ S then c else 0) = ((d : ℝ) - (S.card : ℝ)) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, filter_univ_not_mem S, card_univ_sdiff S,
    nsmul_eq_mul, Nat.cast_sub (by simpa using Finset.card_le_univ S)]

private noncomputable def kernelExcess (etp : ℝ → ℝ → ℝ) {d : ℕ} (y z : Fin d → ℝ) : ℝ :=
  etpVec etp y z + eoeVec etp y + eoeVec etp z - eteVec etp y z

private lemma excessEnergy_eq_sum_kernelExcess (etp : ℝ → ℝ → ℝ) {d M : ℕ} (hM : 1 ≤ M)
    (w : (Fin d → ℝ) → ℝ) :
    excessEnergy etp d M w =
      ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
        w (torusPoint M m) * w (torusPoint M n) *
          kernelExcess etp (torusPoint M m) (torusPoint M n) := by
  rw [excessEnergy_def, periodicEnergy_def, extremeEnergy_def, sum_discretizedTorus hM]
  simp_rw [sum_discretizedTorus hM]
  have h1 : (∑ m : Fin d → Fin M, w (torusPoint M m)) *
      (∑ m : Fin d → Fin M, w (torusPoint M m) * eoeVec etp (torusPoint M m)) =
      ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
        w (torusPoint M m) * w (torusPoint M n) * eoeVec etp (torusPoint M n) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have h2 : ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
      w (torusPoint M m) * w (torusPoint M n) * eoeVec etp (torusPoint M m) =
      ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
        w (torusPoint M m) * w (torusPoint M n) * eoeVec etp (torusPoint M n) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  simp only [kernelExcess, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith [h1, h2]

private def boolPiEquiv (d : ℕ) : (Fin d → Bool) ≃ Finset (Fin d) where
  toFun f := Finset.univ.filter fun ℓ ↦ f ℓ
  invFun P ℓ := decide (ℓ ∈ P)
  left_inv f := funext fun ℓ ↦ by simp
  right_inv P := by ext ℓ; simp

private def boolPairPiEquiv (d : ℕ) :
    (Fin d → Bool × Bool) ≃ Finset (Fin d) × Finset (Fin d) where
  toFun f := (Finset.univ.filter fun ℓ ↦ (f ℓ).1, Finset.univ.filter fun ℓ ↦ (f ℓ).2)
  invFun PQ ℓ := (decide (ℓ ∈ PQ.1), decide (ℓ ∈ PQ.2))
  left_inv f := funext fun ℓ ↦ Prod.ext (by simp) (by simp)
  right_inv PQ := Prod.ext (by ext ℓ; simp) (by ext ℓ; simp)

private def fourTerm (a b c e : ℝ) : Bool × Bool → ℝ
  | (false, false) => a | (true, false) => -b | (false, true) => -c | (true, true) => e

private lemma prod_neg_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ x ∈ s, -f x = (-1 : ℝ) ^ s.card * ∏ x ∈ s, f x := by
  calc ∏ x ∈ s, -f x = ∏ x ∈ s, (-1 : ℝ) * f x := Finset.prod_congr rfl fun _ _ ↦ by ring
    _ = (-1 : ℝ) ^ s.card * ∏ x ∈ s, f x := by rw [Finset.prod_mul_distrib, Finset.prod_const]

private lemma prod_sub_eq_sum_finset {d : ℕ} (a b : Fin d → ℝ) :
    ∏ ℓ : Fin d, (a ℓ - b ℓ) =
      ∑ P : Finset (Fin d), (-1 : ℝ) ^ P.card *
        (∏ ℓ ∈ Finset.univ \ P, a ℓ) * (∏ ℓ ∈ P, b ℓ) := by
  have h0 : ∏ ℓ : Fin d, (a ℓ - b ℓ) =
      ∏ ℓ : Fin d, ∑ t : Bool, if t then -b ℓ else a ℓ :=
    Finset.prod_congr rfl fun ℓ _ ↦ by simp [sub_eq_add_neg, add_comm]
  rw [h0, Fintype.prod_sum, Fintype.sum_equiv (boolPiEquiv d) _ _ fun f ↦ ?_]
  set P : Finset (Fin d) := boolPiEquiv d f
  simp_rw [show ∀ ℓ : Fin d, (if f ℓ then -b ℓ else a ℓ) = if ℓ ∈ P then -b ℓ else a ℓ from
    fun ℓ ↦ by simp [P, boolPiEquiv], Finset.prod_ite, filter_univ_mem, filter_univ_not_mem,
    prod_neg_finset]; ring

private lemma prod_four_eq_sum_finset {d : ℕ} (a b c e : Fin d → ℝ) :
    ∏ ℓ : Fin d, (a ℓ - b ℓ - c ℓ + e ℓ) =
      ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d),
        (-1 : ℝ) ^ (P.card + Q.card) * (∏ ℓ ∈ Finset.univ \ (P ∪ Q), a ℓ) *
          (∏ ℓ ∈ P \ Q, b ℓ) * (∏ ℓ ∈ Q \ P, c ℓ) * (∏ ℓ ∈ P ∩ Q, e ℓ) := by
  have h0 : ∏ ℓ : Fin d, (a ℓ - b ℓ - c ℓ + e ℓ) =
      ∏ ℓ : Fin d, ∑ t : Bool × Bool, fourTerm (a ℓ) (b ℓ) (c ℓ) (e ℓ) t :=
    Finset.prod_congr rfl fun ℓ _ ↦ by simp [Fintype.sum_prod_type, fourTerm]; ring
  rw [h0, Fintype.prod_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (boolPairPiEquiv d) _ _ fun f ↦ ?_
  set P : Finset (Fin d) := (boolPairPiEquiv d f).1
  set Q : Finset (Fin d) := (boolPairPiEquiv d f).2
  have hpiece (ℓ : Fin d) :
      fourTerm (a ℓ) (b ℓ) (c ℓ) (e ℓ) (f ℓ) =
        if ℓ ∈ P then (if ℓ ∈ Q then e ℓ else -b ℓ) else (if ℓ ∈ Q then -c ℓ else a ℓ) := by
    have hP : ℓ ∈ P ↔ (f ℓ).1 = true := by simp [P, boolPairPiEquiv]
    have hQ : ℓ ∈ Q ↔ (f ℓ).2 = true := by simp [Q, boolPairPiEquiv]
    rcases hp : f ℓ with ⟨_ | _, _ | _⟩ <;> simp [hP, hQ, hp, fourTerm]
  have hf1 : (P.filter fun ℓ ↦ ℓ ∈ Q) = P ∩ Q := by ext; simp
  have hf2 : (P.filter fun ℓ ↦ ℓ ∉ Q) = P \ Q := by ext; simp
  have hf3 : ((Finset.univ \ P).filter fun ℓ ↦ ℓ ∈ Q) = Q \ P := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hf4 : ((Finset.univ \ P).filter fun ℓ ↦ ℓ ∉ Q) = Finset.univ \ (P ∪ Q) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union]; tauto
  simp_rw [hpiece]; rw [Finset.prod_ite, filter_univ_mem, filter_univ_not_mem, Finset.prod_ite,
    Finset.prod_ite, hf1, hf2, hf3, hf4, prod_neg_finset, prod_neg_finset]
  have hcard : P.card + Q.card = (P \ Q).card + (Q \ P).card + 2 * (P ∩ Q).card := by
    have hcp := Finset.card_sdiff_add_card_inter P Q
    have hcq := Finset.card_sdiff_add_card_inter Q P
    rw [Finset.inter_comm Q P] at hcq; omega
  have hsign : (-1 : ℝ) ^ (P \ Q).card * (-1 : ℝ) ^ (Q \ P).card =
      (-1 : ℝ) ^ (P.card + Q.card) := by
    rw [← pow_add]; conv_rhs => rw [hcard, pow_add, pow_mul]; norm_num
  calc (∏ ℓ ∈ P ∩ Q, e ℓ) * ((-1 : ℝ) ^ (P \ Q).card * ∏ ℓ ∈ P \ Q, b ℓ) *
        (((-1 : ℝ) ^ (Q \ P).card * ∏ ℓ ∈ Q \ P, c ℓ) * ∏ ℓ ∈ Finset.univ \ (P ∪ Q), a ℓ)
      = ((-1 : ℝ) ^ (P \ Q).card * (-1 : ℝ) ^ (Q \ P).card) *
          (∏ ℓ ∈ Finset.univ \ (P ∪ Q), a ℓ) * (∏ ℓ ∈ P \ Q, b ℓ) *
          (∏ ℓ ∈ Q \ P, c ℓ) * (∏ ℓ ∈ P ∩ Q, e ℓ) := by ring
    _ = _ := by rw [hsign]

private lemma two_mul_kernelExcess_eq {etp : ℝ → ℝ → ℝ} {d : ℕ} (hd : 2 ≤ d) (y z : Fin d → ℝ) :
    2 * kernelExcess etp y z =
      ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d),
        gammaCoeff P Q * energyEta etp 0 ^ (d - (P ∪ Q).card) *
          (∏ ℓ ∈ P \ Q, energyEta etp (y ℓ)) * (∏ ℓ ∈ Q \ P, energyEta etp (z ℓ)) *
          (∏ ℓ ∈ P ∩ Q, etp (y ℓ) (z ℓ)) := by
  have huniv_ne := finset_univ_ne_empty hd
  let a : Fin d → ℝ := fun _ ↦ energyEta etp 0; let b : Fin d → ℝ := fun ℓ ↦ energyEta etp (y ℓ)
  let c : Fin d → ℝ := fun ℓ ↦ energyEta etp (z ℓ); let e : Fin d → ℝ := fun ℓ ↦ etp (y ℓ) (z ℓ)
  have ha (S : Finset (Fin d)) : ∏ ℓ ∈ Finset.univ \ S, a ℓ = energyEta etp 0 ^ (d - S.card) := by
    rw [Finset.prod_const, card_univ_sdiff]
  have term_e : 2 * etpVec etp y z = ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d),
      (if P = Finset.univ ∧ Q = Finset.univ then (2 : ℝ) else 0) *
        energyEta etp 0 ^ (d - (P ∪ Q).card) * (∏ ℓ ∈ P \ Q, b ℓ) *
        (∏ ℓ ∈ Q \ P, c ℓ) * (∏ ℓ ∈ P ∩ Q, e ℓ) := by
    rw [Finset.sum_eq_single Finset.univ, Finset.sum_eq_single Finset.univ]
    · simp [etpVec_apply, e]
    · intro Q _ hQ; simp [hQ]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · intro P _ hP; exact Finset.sum_eq_zero fun Q _ ↦ by simp [hP]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have term_b : 2 * eoeVec etp y = ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d),
      (if Q = ∅ then 2 * (-1 : ℝ) ^ P.card else 0) *
        energyEta etp 0 ^ (d - (P ∪ Q).card) * (∏ ℓ ∈ P \ Q, b ℓ) *
        (∏ ℓ ∈ Q \ P, c ℓ) * (∏ ℓ ∈ P ∩ Q, e ℓ) := by
    rw [show eoeVec etp y = ∏ ℓ : Fin d, (a ℓ - b ℓ) by simp [a, b],
      prod_sub_eq_sum_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_; rw [Finset.sum_eq_single (∅ : Finset (Fin d))]
    · simp [ha P]; ring
    · intro Q _ hQ; simp [hQ]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have term_c : 2 * eoeVec etp z = ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d),
      (if P = ∅ then 2 * (-1 : ℝ) ^ Q.card else 0) *
        energyEta etp 0 ^ (d - (P ∪ Q).card) * (∏ ℓ ∈ P \ Q, b ℓ) *
        (∏ ℓ ∈ Q \ P, c ℓ) * (∏ ℓ ∈ P ∩ Q, e ℓ) := by
    rw [show eoeVec etp z = ∏ ℓ : Fin d, (a ℓ - c ℓ) by simp [a, c],
      prod_sub_eq_sum_finset, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_; rw [Finset.sum_eq_single (∅ : Finset (Fin d))]
    · simp [ha Q]; ring
    · intro P _ hP; simp [hP]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have term_four : 2 * eteVec etp y z = ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d),
      (2 * (-1 : ℝ) ^ (P.card + Q.card)) *
        energyEta etp 0 ^ (d - (P ∪ Q).card) * (∏ ℓ ∈ P \ Q, b ℓ) *
        (∏ ℓ ∈ Q \ P, c ℓ) * (∏ ℓ ∈ P ∩ Q, e ℓ) := by
    rw [show eteVec etp y z = ∏ ℓ : Fin d, (a ℓ - b ℓ - c ℓ + e ℓ) by simp [a, b, c, e],
      prod_four_eq_sum_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ ↦ ?_; rw [ha (P ∪ Q)]; ring
  rw [kernelExcess, mul_sub, mul_add, mul_add, term_e, term_b, term_c, term_four]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  have hcoeff :
      (if P = Finset.univ ∧ Q = Finset.univ then (2 : ℝ) else 0) +
        (if Q = ∅ then 2 * (-1 : ℝ) ^ P.card else 0) +
        (if P = ∅ then 2 * (-1 : ℝ) ^ Q.card else 0) -
        2 * (-1 : ℝ) ^ (P.card + Q.card) = gammaCoeff P Q := by
    simp only [gammaCoeff_def]
    by_cases hP0 : P = ∅ <;> by_cases hQ0 : Q = ∅ <;>
      by_cases hPu : P = Finset.univ <;> by_cases hQu : Q = Finset.univ <;>
      simp [hP0, hQ0, hPu, hQu, huniv_ne, huniv_ne.symm]
  rw [← hcoeff]; dsimp only [b, c, e]; ring

private lemma sum_alphaRowPoint_add_symm {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) (m n : Fin d → Fin M) :
    (∑ k : Fin d, alphaRowPoint etp (torusPoint M m) (torusRowOf k n)) +
      (∑ k : Fin d, alphaRowPoint etp (torusPoint M n) (torusRowOf k m)) =
      2 * kernelExcess etp (torusPoint M m) (torusPoint M n) := by
  have hsymm (ℓ : Fin d) : etp (torusPoint M n ℓ) (torusPoint M m ℓ) =
      etp (torusPoint M m ℓ) (torusPoint M n ℓ) :=
    hetp.symm (torusCoord_mem_Ico hM (n ℓ)) (torusCoord_mem_Ico hM (m ℓ))
  let rest (P Q : Finset (Fin d)) : ℝ :=
    energyEta etp 0 ^ (d - (P ∪ Q).card) * (∏ ℓ ∈ P \ Q, energyEta etp (torusPoint M m ℓ)) *
      (∏ ℓ ∈ Q \ P, energyEta etp (torusPoint M n ℓ)) *
      (∏ ℓ ∈ P ∩ Q, etp (torusPoint M m ℓ) (torusPoint M n ℓ))
  let F (P Q : Finset (Fin d)) : ℝ :=
    gammaCoeff P Q / (2 * (d : ℝ) - (P.card : ℝ) - (Q.card : ℝ)) * rest P Q
  have hS1 : ∑ k : Fin d, alphaRowPoint etp (torusPoint M m) (torusRowOf k n) =
      ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d), ((d : ℝ) - (Q.card : ℝ)) * F P Q := by
    simp_rw [alphaRowPoint_torusRowOf]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [sum_ite_not_mem Q]; dsimp only [F, rest]; ring
  have hS2 : ∑ k : Fin d, alphaRowPoint etp (torusPoint M n) (torusRowOf k m) =
      ∑ P : Finset (Fin d), ∑ Q : Finset (Fin d), ((d : ℝ) - (P.card : ℝ)) * F P Q := by
    simp_rw [alphaRowPoint_torusRowOf]; rw [Finset.sum_comm]
    calc ∑ P, ∑ k, ∑ Q, _ = ∑ P, ∑ Q, ∑ k, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ Q, ∑ P, ∑ k, _ := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
          rw [sum_ite_not_mem P]; dsimp only [F, rest]
          rw [gammaCoeff_symm Q P, Finset.union_comm Q P, Finset.inter_comm Q P,
            Finset.prod_congr rfl (fun ℓ _ ↦ hsymm ℓ),
            show 2 * (d : ℝ) - (Q.card : ℝ) - (P.card : ℝ) =
              2 * (d : ℝ) - (P.card : ℝ) - (Q.card : ℝ) by ring]; ring
  rw [hS1, hS2, ← Finset.sum_add_distrib, two_mul_kernelExcess_eq hd]
  refine Finset.sum_congr rfl fun P _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  by_cases hPQ : P = Finset.univ ∧ Q = Finset.univ
  · rcases hPQ with ⟨rfl, rfl⟩; simp [F, gammaCoeff_def, finset_univ_ne_empty hd]
  · have hden : 2 * (d : ℝ) - (P.card : ℝ) - (Q.card : ℝ) ≠ 0 := by
      have hPc : P.card ≤ d := by simpa using Finset.card_le_univ P
      have hQc : Q.card ≤ d := by simpa using Finset.card_le_univ Q
      have hlt : P.card + Q.card < 2 * d := by
        by_contra hge
        have hPe : P.card = d := by omega
        have hQe : Q.card = d := by omega
        exact hPQ ⟨Finset.eq_univ_of_card P (by simpa [Finset.card_fin] using hPe),
          Finset.eq_univ_of_card Q (by simpa [Finset.card_fin] using hQe)⟩
      have hltR : (P.card : ℝ) + (Q.card : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hlt
      linarith
    rw [← add_mul]; dsimp only [F]
    have hnum : ((d : ℝ) - (Q.card : ℝ)) + ((d : ℝ) - (P.card : ℝ)) =
        2 * (d : ℝ) - (P.card : ℝ) - (Q.card : ℝ) := by ring
    rw [← mul_assoc, hnum, mul_div_cancel₀ _ hden]; dsimp only [rest]; ring

private lemma sum_k_alphaRowPoint_torusRowOf {etp : ℝ → ℝ → ℝ} {d M : ℕ}
    (x : Fin d → ℝ) (n : Fin d → Fin M) :
    ∑ k : Fin d, alphaRowPoint etp x (torusRowOf k n) =
      ∑ P : Finset (Fin d), ∑ Q ∈ Finset.univ.filter (· ≠ Finset.univ),
        ((d : ℝ) - (Q.card : ℝ)) / (2 * (d : ℝ) - (P.card : ℝ) - (Q.card : ℝ)) *
          gammaCoeff P Q * energyEta etp 0 ^ (d - (P ∪ Q).card) *
          (∏ ℓ ∈ P \ Q, energyEta etp (x ℓ)) * (∏ ℓ ∈ Q \ P, energyEta etp (torusPoint M n ℓ)) *
          (∏ ℓ ∈ P ∩ Q, etp (x ℓ) (torusPoint M n ℓ)) := by
  simp_rw [alphaRowPoint_torusRowOf]; rw [Finset.sum_comm]
  calc ∑ P, ∑ k, ∑ Q, _ = ∑ P, ∑ Q, ∑ k, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        by_cases hQu : Q = Finset.univ
        · simp [hQu]
        · simp only [hQu, ne_eq, not_false_eq_true, ↓reduceIte]; rw [sum_ite_not_mem Q]; ring

private lemma sum_n_prod_eta_etp {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {d M : ℕ} (hM : 1 ≤ M) (m : Fin d → Fin M) (P Q : Finset (Fin d)) :
    ∑ n : Fin d → Fin M,
        (∏ ℓ ∈ Q \ P, energyEta etp (torusPoint M n ℓ)) *
          (∏ ℓ ∈ P ∩ Q, etp (torusPoint M m ℓ) (torusPoint M n ℓ)) =
      (M : ℝ) ^ d * (energyRowSum etp M / (M : ℝ)) ^ Q.card := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hfactor (n : Fin d → Fin M) :
      (∏ ℓ ∈ Q \ P, energyEta etp (torusPoint M n ℓ)) *
        (∏ ℓ ∈ P ∩ Q, etp (torusPoint M m ℓ) (torusPoint M n ℓ)) =
        ∏ ℓ : Fin d, if ℓ ∈ Q then
          (if ℓ ∈ P then etp (torusPoint M m ℓ) (torusCoord M (n ℓ))
           else energyEta etp (torusCoord M (n ℓ))) else 1 := by
    rw [Finset.prod_ite, filter_univ_mem, filter_univ_not_mem, Finset.prod_const_one, mul_one,
      Finset.prod_ite, show (Q.filter fun ℓ ↦ ℓ ∈ P) = P ∩ Q by ext; simp [and_comm],
      show (Q.filter fun ℓ ↦ ℓ ∉ P) = Q \ P by ext; simp]
    simp only [torusPoint_apply]; ring
  simp_rw [hfactor]
  rw [sum_pi_prod (fun ℓ j ↦ if ℓ ∈ Q then
    (if ℓ ∈ P then etp (torusPoint M m ℓ) (torusCoord M j)
     else energyEta etp (torusCoord M j)) else 1)]
  have hcol (ℓ : Fin d) :
      ∑ j : Fin M, (if ℓ ∈ Q then
        (if ℓ ∈ P then etp (torusPoint M m ℓ) (torusCoord M j)
         else energyEta etp (torusCoord M j)) else 1) =
        if ℓ ∈ Q then energyRowSum etp M else (M : ℝ) := by
    by_cases hℓQ : ℓ ∈ Q
    · by_cases hℓP : ℓ ∈ P <;> simp only [hℓQ, hℓP, ↓reduceIte]
      · exact hetp.rowSum_eq hM (m ℓ)
      · exact sum_energyEta_eq hetp hM
    · simp [hℓQ]
  calc ∏ ℓ : Fin d, ∑ j : Fin M, _
      = ∏ ℓ : Fin d, if ℓ ∈ Q then energyRowSum etp M else (M : ℝ) :=
        Finset.prod_congr rfl fun ℓ _ ↦ hcol ℓ
    _ = energyRowSum etp M ^ Q.card * (M : ℝ) ^ (d - Q.card) := by
        rw [Finset.prod_ite, filter_univ_mem, filter_univ_not_mem, Finset.prod_const,
          Finset.prod_const, card_univ_sdiff Q]
    _ = (M : ℝ) ^ d * (energyRowSum etp M / (M : ℝ)) ^ Q.card := by
        rw [div_pow, pow_sub₀ _ hM0 (by simpa using Finset.card_le_univ Q)]; ring

private lemma sum_alphaRowConst_eq_sum_alphaRowPoint {etp : ℝ → ℝ → ℝ}
    (hetp : IsEnergyTriple etp) {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) (m : Fin d → Fin M) :
    ∑ k : Fin d, alphaRowConst etp (torusRowOf k m) =
      ∑ R : TorusRow d M, alphaRowPoint etp (torusPoint M m) R := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have huniv_ne := finset_univ_ne_empty hd
  let G (P Q : Finset (Fin d)) : ℝ :=
    ((d : ℝ) - (Q.card : ℝ)) / (2 * (d : ℝ) - (P.card : ℝ) - (Q.card : ℝ)) *
      (energyRowSum etp M / (M : ℝ)) ^ Q.card * gammaCoeff P Q *
      energyEta etp 0 ^ (d - (P ∪ Q).card) * (∏ ℓ ∈ P \ Q, energyEta etp (torusPoint M m ℓ))
  have hLHS : ∑ k : Fin d, alphaRowConst etp (torusRowOf k m) =
      (M : ℝ) ^ (d - 1) * ∑ P : Finset (Fin d), ∑ Q ∈ Finset.univ.filter (· ≠ Finset.univ),
        G P Q := by
    simp_rw [alphaRowConst_torusRowOf]; rw [Finset.sum_comm]
    calc ∑ P, ∑ k, ∑ Q, _ = ∑ P, ∑ Q, ∑ k, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ P, ∑ Q ∈ Finset.univ.filter (· ≠ Finset.univ), (M : ℝ) ^ (d - 1) * G P Q := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          by_cases hQu : Q = Finset.univ
          · simp [hQu]
          · simp only [hQu, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
            rw [sum_ite_not_mem (P \ Q)]
            by_cases hPQ : P \ Q = Finset.univ
            · have hP : P = Finset.univ := Finset.eq_univ_iff_forall.mpr fun ℓ ↦
                (Finset.mem_sdiff.mp (hPQ ▸ Finset.mem_univ ℓ)).1
              have hQ : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ ↦
                (Finset.mem_sdiff.mp (hPQ ▸ Finset.mem_univ ℓ)).2 hℓ
              have hg : gammaCoeff P Q = 0 := by rw [hP, hQ, gammaCoeff_def]; simp [huniv_ne]
              simp [G, hg]
            · have hlt : (P \ Q).card < d :=
                lt_of_le_of_ne (by simpa using Finset.card_le_univ (P \ Q))
                  fun hc ↦ hPQ (Finset.eq_univ_of_card _ (by simpa using hc))
              have hden : (d : ℝ) - ((P \ Q).card : ℝ) ≠ 0 := by
                have : ((P \ Q).card : ℝ) < (d : ℝ) := by exact_mod_cast hlt
                linarith
              dsimp only [G]; field_simp
      _ = _ := by simp_rw [← Finset.mul_sum]
  have hRHS_sum : ∑ n : Fin d → Fin M,
      ∑ k : Fin d, alphaRowPoint etp (torusPoint M m) (torusRowOf k n) =
      (M : ℝ) ^ d * ∑ P : Finset (Fin d), ∑ Q ∈ Finset.univ.filter (· ≠ Finset.univ), G P Q := by
    simp_rw [sum_k_alphaRowPoint_torusRowOf]; rw [Finset.sum_comm]
    calc ∑ P, ∑ n, ∑ Q ∈ _, _ = ∑ P, ∑ Q ∈ _, ∑ n, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, sum_n_prod_eta_etp hetp hM m P Q]
          dsimp only [G]; ring
  have hdouble := sum_torusRow_eq (d := d) (M := M) (fun R ↦ alphaRowPoint etp (torusPoint M m) R)
  have hm1 : (M : ℝ) ^ d = (M : ℝ) * (M : ℝ) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hRHS_sum, hm1, mul_assoc] at hdouble
  exact hLHS.trans (mul_left_cancel₀ hM0 hdouble.symm)

private lemma sum_alphaRowConst_eq_excessEnergy {etp : ℝ → ℝ → ℝ}
    (hetp : IsEnergyTriple etp) {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) (r : ℝ) :
    r ^ 2 * ∑ R : TorusRow d M, alphaRowConst etp R =
      excessEnergy etp d M (constRowWeight M r) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hstep : (M : ℝ) ^ 2 * ∑ R : TorusRow d M, alphaRowConst etp R =
      ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
        ∑ k : Fin d, alphaRowPoint etp (torusPoint M m) (torusRowOf k n) := by
    calc (M : ℝ) ^ 2 * ∑ R, alphaRowConst etp R
        = (M : ℝ) * ((M : ℝ) * ∑ R, alphaRowConst etp R) := by ring
      _ = (M : ℝ) * ∑ m, ∑ R, alphaRowPoint etp (torusPoint M m) R := by
          rw [sum_torusRow_eq]; exact congrArg ((M : ℝ) * ·) (Finset.sum_congr rfl fun m _ ↦
            sum_alphaRowConst_eq_sum_alphaRowPoint hetp hd hM m)
      _ = ∑ m, (M : ℝ) * ∑ R, alphaRowPoint etp (torusPoint M m) R := Finset.mul_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun m _ ↦ sum_torusRow_eq _
  have hsum_k : (M : ℝ) ^ 2 * ∑ R : TorusRow d M, alphaRowConst etp R =
      ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
        kernelExcess etp (torusPoint M m) (torusPoint M n) := by
    have hdbl : 2 * ((M : ℝ) ^ 2 * ∑ R : TorusRow d M, alphaRowConst etp R) =
        2 * ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
          kernelExcess etp (torusPoint M m) (torusPoint M n) := by
      calc 2 * ((M : ℝ) ^ 2 * ∑ R, alphaRowConst etp R)
          = (∑ m, ∑ n, ∑ k, alphaRowPoint etp (torusPoint M m) (torusRowOf k n)) +
              (∑ m, ∑ n, ∑ k, alphaRowPoint etp (torusPoint M n) (torusRowOf k m)) := by
            rw [two_mul]; conv_lhs => lhs; rw [hstep]
            conv_lhs => rhs; rw [hstep, Finset.sum_comm]
        _ = ∑ m, ∑ n, ((∑ k, alphaRowPoint etp (torusPoint M m) (torusRowOf k n)) +
              (∑ k, alphaRowPoint etp (torusPoint M n) (torusRowOf k m))) := by
            simp_rw [← Finset.sum_add_distrib]
        _ = ∑ m, ∑ n, 2 * kernelExcess etp (torusPoint M m) (torusPoint M n) :=
            Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
              sum_alphaRowPoint_add_symm hetp hd hM m n
        _ = _ := by simp_rw [← Finset.mul_sum]
    linarith
  rw [excessEnergy_eq_sum_kernelExcess etp hM]
  simp_rw [constRowWeight_apply, show ∀ m n : Fin d → Fin M,
    r / (M : ℝ) * (r / (M : ℝ)) * kernelExcess etp (torusPoint M m) (torusPoint M n) =
      (r / (M : ℝ)) ^ 2 * kernelExcess etp (torusPoint M m) (torusPoint M n) by
    intro _ _; ring, ← Finset.mul_sum, ← hsum_k]; field_simp

/-- Row-sum excess identity: for $d \ge 2$, $M \ge 1$, any weight $w : G \to \mathbb{R}$, and
any $r \in \mathbb{R}$,
$\varepsilon_{\mathcal{T}}(w) - \varepsilon_{\mathcal{T}}(w_r) =
\sum_R g_R(w, r) \bigl(\sum_{\mathbf{x} \in R} w(\mathbf{x}) - r\bigr)$. -/
theorem excessEnergy_sub_constRowWeight_eq {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) (w : (Fin d → ℝ) → ℝ) (r : ℝ) :
    excessEnergy etp d M w - excessEnergy etp d M (constRowWeight M r) =
      ∑ R : TorusRow d M, rowLinearForm etp d M R w r * ((∑ x ∈ torusRowSet R, w x) - r) := by
  let u : (Fin d → Fin M) → ℝ := fun m ↦ w (torusPoint M m)
  let Q₁ : ℝ := ∑ R : TorusRow d M,
    (∑ m : Fin d → Fin M, alphaRowPoint etp (torusPoint M m) R * u m) *
      ∑ t : Fin M, u (torusRowCoordPoint R t)
  let L₁ : ℝ := ∑ R : TorusRow d M, alphaRowConst etp R * ∑ t : Fin M, u (torusRowCoordPoint R t)
  let L₂ : ℝ := ∑ R : TorusRow d M, ∑ m : Fin d → Fin M, alphaRowPoint etp (torusPoint M m) R * u m
  have hrhs : ∑ R : TorusRow d M, rowLinearForm etp d M R w r * ((∑ x ∈ torusRowSet R, w x) - r) =
      Q₁ + r * L₁ - r * L₂ - r ^ 2 * ∑ R : TorusRow d M, alphaRowConst etp R := by
    have hterm (R : TorusRow d M) :
        rowLinearForm etp d M R w r * ((∑ x ∈ torusRowSet R, w x) - r) =
          (∑ m : Fin d → Fin M, alphaRowPoint etp (torusPoint M m) R * u m) *
            (∑ t : Fin M, u (torusRowCoordPoint R t)) +
          r * (alphaRowConst etp R * ∑ t : Fin M, u (torusRowCoordPoint R t)) -
          r * (∑ m : Fin d → Fin M, alphaRowPoint etp (torusPoint M m) R * u m) -
          r ^ 2 * alphaRowConst etp R := by
      rw [rowLinearForm_def, sum_discretizedTorus hM, sum_torusRowSet hM]
      change ((∑ m, alphaRowPoint etp (torusPoint M m) R * u m) + alphaRowConst etp R * r) *
        ((∑ t, u (torusRowCoordPoint R t)) - r) = _; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hflat : Q₁ = ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
      u m * u n * ∑ k : Fin d, alphaRowPoint etp (torusPoint M m) (torusRowOf k n) := by
    have h0 := sum_torusRow_mul_eq (d := d) (M := M) (fun R n ↦
      (∑ m : Fin d → Fin M, alphaRowPoint etp (torusPoint M m) R * u m) * u n)
    simp_rw [← Finset.mul_sum] at h0; dsimp only [Q₁]; rw [h0]
    calc ∑ n, ∑ k, (∑ m, alphaRowPoint etp (torusPoint M m) (torusRowOf k n) * u m) * u n
        = ∑ n, ∑ m, ∑ k, u m * u n * alphaRowPoint etp (torusPoint M m) (torusRowOf k n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ m, ∑ n, ∑ k, u m * u n * alphaRowPoint etp (torusPoint M m) (torusRowOf k n) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
          (Finset.mul_sum _ _ _).symm
  have hquad : 2 * Q₁ = 2 * excessEnergy etp d M w := by
    have hswap : ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
          u m * u n * ∑ k : Fin d, alphaRowPoint etp (torusPoint M m) (torusRowOf k n) =
        ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
          u m * u n * ∑ k : Fin d, alphaRowPoint etp (torusPoint M n) (torusRowOf k m) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by rw [mul_comm (u m)]
    calc 2 * Q₁ = (∑ m, ∑ n, u m * u n * ∑ k, alphaRowPoint etp (torusPoint M m) (torusRowOf k n)) +
          (∑ m, ∑ n, u m * u n * ∑ k, alphaRowPoint etp (torusPoint M n) (torusRowOf k m)) := by
          rw [two_mul, hflat]; conv_lhs => rhs; rw [hswap]
      _ = ∑ m, ∑ n, u m * u n * ((∑ k, alphaRowPoint etp (torusPoint M m) (torusRowOf k n)) +
            (∑ k, alphaRowPoint etp (torusPoint M n) (torusRowOf k m))) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
            rw [← mul_add, ← Finset.sum_add_distrib]
      _ = ∑ m, ∑ n, u m * u n * (2 * kernelExcess etp (torusPoint M m) (torusPoint M n)) :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
            rw [sum_alphaRowPoint_add_symm hetp hd hM m n]
      _ = 2 * excessEnergy etp d M w := by
          rw [excessEnergy_eq_sum_kernelExcess etp hM]; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
            dsimp only [u]; ring
  have hlin : L₁ = L₂ := by
    have h0 := sum_torusRow_mul_eq (d := d) (M := M) (fun R m ↦ alphaRowConst etp R * u m)
    simp_rw [← Finset.mul_sum] at h0; dsimp only [L₁, L₂]; rw [h0]
    calc ∑ m, ∑ k, alphaRowConst etp (torusRowOf k m) * u m
        = ∑ m, (∑ k, alphaRowConst etp (torusRowOf k m)) * u m := by simp_rw [Finset.sum_mul]
      _ = ∑ m, (∑ R, alphaRowPoint etp (torusPoint M m) R) * u m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [sum_alphaRowConst_eq_sum_alphaRowPoint hetp hd hM m]
      _ = _ := by simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  have hQ₁ : Q₁ = excessEnergy etp d M w := by linarith
  rw [hrhs, hQ₁, hlin, sum_alphaRowConst_eq_excessEnergy hetp hd hM r]; ring

/-- Constant-row-sum rigidity: if every row sum of $w$ equals $r$, then
$\varepsilon_{\mathcal{T}}(w) = \varepsilon_{\mathcal{T}}(w_r)$. -/
theorem excessEnergy_eq_constRowWeight_of_rowSum {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) (w : (Fin d → ℝ) → ℝ) (r : ℝ)
    (hrow : ∀ R : TorusRow d M, ∑ x ∈ torusRowSet R, w x = r) :
    excessEnergy etp d M w = excessEnergy etp d M (constRowWeight M r) := by
  have hdiff := excessEnergy_sub_constRowWeight_eq hetp hd hM w r
  have hzero : ∑ R : TorusRow d M, rowLinearForm etp d M R w r * ((∑ x ∈ torusRowSet R, w x) - r) =
      0 := Finset.sum_eq_zero fun R _ ↦ by simp [hrow R]
  linarith [hdiff, hzero]

end Papers.arxiv_2502_20828
