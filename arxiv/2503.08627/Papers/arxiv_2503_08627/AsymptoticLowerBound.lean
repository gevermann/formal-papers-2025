module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.AsymptoticCount

/-!
# Section 3 Asymptotic Counting: Lower Bound and General Asymptotic Formula

This module formalizes the second half of Section 3 (`sec:thmproof`) of Abiad, van de Berg, and
Simoens, *Counting cospectral graphs obtained via switching* (`arXiv:2503.08627`):

1. **Shared labeled tuple-bound lemma**: upper bound `m * n ^ (m - 1) * |𝒯_{n-1}(Q, Γ)|` on the
   number of graphs in `𝒮_n(Q, Γ)` (and their `Q`-switches) admitting an auxiliary switching tuple
   distinct from `[m]`, with `o(|𝒮_n(Q, Γ)|)` decay (`isLittleO_mul_pow_card_calT_pred_calS`).
2. **Lemma 13 (`lem:sizeS'`)**: asymptotic size of the non-exceptional unique-switching subset
   $\mathcal{S}_n'(Q,\Gamma)$ (`isEquivalent_card_calSPrime`).
3. **Lemma 14 (`lem:isodoubless'`)**: each isomorphism class contains at most
   $|\mathrm{Aut}_Q(\Gamma)|$ elements in $\mathcal{S}_n'(Q,\Gamma)$ (`card_isoClass_calSPrime_le`).
4. **Lemma 15 (`lem:lowerbound`)**: dichotomy between zero cospectral mates and the asymptotic
   lower bound $(1 / |\mathrm{Aut}_Q(\Gamma)|) |\mathcal{V}_Q|^{n-m} g_{n-m} (1 - o(1))$
   (`exists_mate_iff_isSwitchingDistinguishing`, `qGammaMateCount_lowerBound`).
5. **Theorem 2 (`thm:generalasymp`)**: exact asymptotic formula for `qGammaMateCount Q Γ n` when
   `(Q, Γ)`-switching is distinguishing and produces at least one cospectral mate
   (`qGammaMateCount_asymptotic`).

## Main declarations

- `Papers.«arxiv-2503.08627».card_calS_exists_other_tuple_le`
- `Papers.«arxiv-2503.08627».isLittleO_mul_pow_card_calT_pred_base`
- `Papers.«arxiv-2503.08627».isLittleO_mul_pow_card_calT_pred_calS`
- `Papers.«arxiv-2503.08627».isEquivalent_card_calSPrime`
- `Papers.«arxiv-2503.08627».card_isoClass_calSPrime_le`
- `Papers.«arxiv-2503.08627».exists_mate_iff_isSwitchingDistinguishing`
- `Papers.«arxiv-2503.08627».qGammaMateCount_lowerBound`
- `Papers.«arxiv-2503.08627».qGammaMateCount_asymptotic`

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`),
Section 3 (`sec:thmproof`, lines 433–578): `\label{thm:generalasymp}`, `\label{lem:sizeS'}`,
`\label{lem:isodoubless'}`, and `\label{lem:lowerbound}`.
-/

public section

namespace Papers.arxiv_2503_08627

open Filter Asymptotics
open scoped Topology Finset Matrix

/-! ### 0. Orthogonal Transpose, Outside Switching, and Isomorphism Rigidity Helpers -/

/-- Orthogonal multiplication `v ↦ Qᵀ *ᵥ v` gives a bijection between `Q.respectingVecs` and
`Qᵀ.respectingVecs`. -/
def respectingVecsTransposeEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ) :
    Q.respectingVecs ≃ Qᵀ.respectingVecs where
  toFun v := ⟨Qᵀ *ᵥ v.1, by
    have hv := (Matrix.mem_respectingVecs Q v.1).mp v.2
    rw [Matrix.mem_respectingVecs]
    refine ⟨hv.2, ?_⟩
    rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff V ℝ).mp hQ, Matrix.one_mulVec]
    exact hv.1⟩
  invFun w := ⟨Q *ᵥ w.1, by
    have hw := (Matrix.mem_respectingVecs Qᵀ w.1).mp w.2
    rw [Matrix.mem_respectingVecs]
    refine ⟨?_, ?_⟩
    · simpa [Matrix.transpose_transpose] using hw.2
    · rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hQ, Matrix.one_mulVec]
      exact hw.1⟩
  left_inv v := Subtype.ext <| by
    change Q *ᵥ (Qᵀ *ᵥ v.1) = v.1
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff V ℝ).mp hQ, Matrix.one_mulVec]
  right_inv w := Subtype.ext <| by
    change Qᵀ *ᵥ (Q *ᵥ w.1) = w.1
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hQ, Matrix.one_mulVec]

/-- `Qᵀ.respectingVecs` and `Q.respectingVecs` have the same cardinality when `Q` is
orthogonal. -/
theorem card_respectingVecs_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ) :
    Nat.card Qᵀ.respectingVecs = Nat.card Q.respectingVecs :=
  (Nat.card_congr (respectingVecsTransposeEquiv hQ)).symm

/-- Switching on `firstEmb h` leaves the induced subgraph on `restEmb h` unchanged. -/
theorem qSwitch_comap_restEmb {m n : ℕ} (h : m ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Q : Matrix (Fin m) (Fin m) ℝ) :
    (G.qSwitch Q (firstEmb h)).comap (restEmb h) = G.comap (restEmb h) := by
  ext y₁ y₂
  have hy₁ : restEmb h y₁ ∉ Set.range (firstEmb h) :=
    Set.disjoint_right.mp (disjoint_range_firstEmb_restEmb h) ⟨y₁, rfl⟩
  have hy₂ : restEmb h y₂ ∉ Set.range (firstEmb h) :=
    Set.disjoint_right.mp (disjoint_range_firstEmb_restEmb h) ⟨y₂, rfl⟩
  exact SimpleGraph.qSwitch_adj_outside G Q (firstEmb h) hy₁ hy₂

/-- For an orthogonal matrix `Q`, the switched graph of a `Q`-switching graph is a
`Qᵀ`-switching graph. -/
theorem isSwitchingGraph_toGraph_mem_switchingGraphs_transpose {V : Type*} [Fintype V]
    [DecidableEq V] {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ)
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hΓ : Matrix.IsSwitchingGraph Q Γ) :
    hΓ.toGraph ∈ switchingGraphs Qᵀ := by
  classical
  rw [mem_switchingGraphs_iff, Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def,
    Matrix.transpose_transpose]
  have hadj : hΓ.toGraph.adjMatrix ℝ = Qᵀ * Γ.adjMatrix ℝ * Q := by
    ext i j
    rw [SimpleGraph.adjMatrix_apply]
    by_cases h1 : hΓ.toGraph.Adj i j
    · rw [ite_eq_left_iff.mpr (fun hna ↦ False.elim (hna h1))]
      exact ((Matrix.IsAdjMatrix.toGraph_adj hΓ i j).mp h1).symm
    · rw [ite_eq_right_iff.mpr (fun ha ↦ False.elim (h1 ha))]
      have hne1 : Matrix.switchedAdjMatrix Q Γ i j ≠ 1 :=
        fun heq ↦ h1 ((Matrix.IsAdjMatrix.toGraph_adj hΓ i j).mpr heq)
      exact ((hΓ.zero_or_one i j).resolve_right hne1).symm
  have hQQ := (Matrix.mem_orthogonalGroup_iff V ℝ).mp hQ
  have hback : Q * hΓ.toGraph.adjMatrix ℝ * Qᵀ = Γ.adjMatrix ℝ := by
    rw [hadj]
    calc Q * (Qᵀ * Γ.adjMatrix ℝ * Q) * Qᵀ
        = (Q * Qᵀ) * Γ.adjMatrix ℝ * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = Γ.adjMatrix ℝ := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
  rw [hback]
  exact SimpleGraph.isAdjMatrix_adjMatrix ℝ Γ

private lemma exists_perm_firstEmb_of_mapsFirst {m n : ℕ} (h : m ≤ n)
    {G₁ G₂ : SimpleGraph (Fin n)} (φ : G₁ ≃g G₂)
    (hmaps : ∀ i : Fin m, φ (firstEmb h i) ∈ Set.range (firstEmb h)) :
    ∃ α : Equiv.Perm (Fin m), ∀ i : Fin m, φ (firstEmb h i) = firstEmb h (α i) := by
  classical
  let f : Fin m → Set.range (firstEmb h) := fun j ↦ ⟨φ (firstEmb h j), hmaps j⟩
  have hinj : Function.Injective f := fun j₁ j₂ hEq ↦
    (firstEmb h).injective (φ.injective (Subtype.mk.inj hEq))
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, (Fintype.card_range (firstEmb h)).symm⟩).2
  let toF : Fin m → Fin m := fun i ↦ (hmaps i).choose
  have htoF : ∀ i, firstEmb h (toF i) = φ (firstEmb h i) := fun i ↦ (hmaps i).choose_spec
  let invF : Fin m → Fin m := fun i ↦ (hsurj ⟨firstEmb h i, ⟨i, rfl⟩⟩).choose
  have hinvF : ∀ i, φ (firstEmb h (invF i)) = firstEmb h i := fun i ↦
    Subtype.mk.inj (hsurj ⟨firstEmb h i, ⟨i, rfl⟩⟩).choose_spec
  refine ⟨⟨toF, invF, fun i ↦ (firstEmb h).injective (φ.injective ?_),
    fun i ↦ (firstEmb h).injective ?_⟩, fun i ↦ (htoF i).symm⟩
  · rw [hinvF (toF i), htoF i]
  · rw [htoF (invF i), hinvF i]

private lemma exists_iso_comap_restEmb_of_mapsFirst {m n : ℕ} (h : m ≤ n)
    {G₁ G₂ : SimpleGraph (Fin n)} (φ : G₁ ≃g G₂)
    (hmaps : ∀ i : Fin m, φ (firstEmb h i) ∈ Set.range (firstEmb h)) :
    ∃ ψ : G₁.comap (restEmb h) ≃g G₂.comap (restEmb h),
      ∀ y : Fin (n - m), φ (restEmb h y) = restEmb h (ψ y) := by
  classical
  obtain ⟨α, hα⟩ := exists_perm_firstEmb_of_mapsFirst h φ hmaps
  have hrest_mem : ∀ y : Fin (n - m), φ (restEmb h y) ∈ Set.range (restEmb h) := fun y ↦ by
    rw [range_restEmb_eq_compl h, Set.mem_compl_iff]
    rintro ⟨i, hi⟩
    have hcontra : restEmb h y = firstEmb h (α⁻¹ i) := by
      apply φ.injective
      rw [hα (α⁻¹ i), Equiv.Perm.inv_def, α.apply_symm_apply, hi]
    exact Set.disjoint_right.mp (disjoint_range_firstEmb_restEmb h) ⟨y, rfl⟩
      ⟨α⁻¹ i, hcontra.symm⟩
  let toF : Fin (n - m) → Fin (n - m) := fun y ↦ (hrest_mem y).choose
  have htoF : ∀ y, restEmb h (toF y) = φ (restEmb h y) := fun y ↦ (hrest_mem y).choose_spec
  have hrest_inv : ∀ y : Fin (n - m), φ.symm (restEmb h y) ∈ Set.range (restEmb h) := fun y ↦ by
    rw [range_restEmb_eq_compl h, Set.mem_compl_iff]
    rintro ⟨i, hi⟩
    have heq : restEmb h y = φ (firstEmb h i) := by
      have := congrArg φ hi
      simpa using this.symm
    exact Set.disjoint_right.mp (disjoint_range_firstEmb_restEmb h) ⟨y, rfl⟩
      ⟨α i, (hα i).symm.trans heq.symm⟩
  let invF : Fin (n - m) → Fin (n - m) := fun y ↦ (hrest_inv y).choose
  have hinvF : ∀ y, restEmb h (invF y) = φ.symm (restEmb h y) := fun y ↦ (hrest_inv y).choose_spec
  refine ⟨
    { toFun := toF
      invFun := invF
      left_inv := fun y ↦ (restEmb h).injective (by rw [hinvF, htoF, φ.symm_apply_apply])
      right_inv := fun y ↦ (restEmb h).injective (by rw [htoF, hinvF, φ.apply_symm_apply])
      map_rel_iff' := fun {y₁ y₂} ↦ by
        change G₂.Adj (restEmb h (toF y₁)) (restEmb h (toF y₂)) ↔
          G₁.Adj (restEmb h y₁) (restEmb h y₂)
        rw [htoF y₁, htoF y₂]
        exact φ.map_rel_iff }, fun y ↦ (htoF y).symm⟩

/-- If `φ : G₁ ≃g G₂` maps `Set.range (firstEmb h)` into itself, and `G₁, G₂` have canonical
asymmetric outside subgraphs on `restEmb h`, then `φ` fixes `restEmb h` pointwise. -/
theorem eq_restEmb_of_iso_of_mapsFirst {m n : ℕ} (h : m ≤ n) {G₁ G₂ : SimpleGraph (Fin n)}
    (φ : G₁ ≃g G₂) (hmaps : ∀ i : Fin m, φ (firstEmb h i) ∈ Set.range (firstEmb h))
    (hrep₁ : G₁.comap (restEmb h) ∈ canonicalReps (n - m))
    (hrep₂ : G₂.comap (restEmb h) ∈ canonicalReps (n - m))
    (hasym : IsAsymmetric (G₁.comap (restEmb h))) (y : Fin (n - m)) :
    φ (restEmb h y) = restEmb h y := by
  obtain ⟨ψ, hψ⟩ := exists_iso_comap_restEmb_of_mapsFirst h φ hmaps
  have hceq : G₁.comap (restEmb h) = G₂.comap (restEmb h) :=
    eq_of_mem_canonicalReps_of_iso hrep₁ hrep₂ ψ
  let ψ_aut : G₁.comap (restEmb h) ≃g G₁.comap (restEmb h) :=
    { toEquiv := ψ.toEquiv
      map_rel_iff' := fun {a b} ↦
        (congrFun (congrFun (congrArg SimpleGraph.Adj hceq) (ψ a)) (ψ b)).to_iff.trans
          ψ.map_rel_iff }
  have hψ1 : ψ_aut = 1 := by
    rw [isAsymmetric_iff_isRigid, SimpleGraph.isRigid_iff] at hasym
    exact hasym ψ_aut
  have hy : ψ y = y := congrArg (fun e : G₁.comap (restEmb h) ≃g G₁.comap (restEmb h) ↦ e y) hψ1
  rw [hψ y, hy]

/-- If `φ : G₁ ≃g G₂` fixes `firstEmb h` pointwise and `G₁, G₂` have canonical asymmetric
outside subgraphs on `restEmb h`, then `G₁ = G₂`. -/
theorem eq_of_iso_of_firstEmb_of_canonicalReps_asymmetric {m n : ℕ} (h : m ≤ n)
    {G₁ G₂ : SimpleGraph (Fin n)} (φ : G₁ ≃g G₂)
    (hfix : ∀ i : Fin m, φ (firstEmb h i) = firstEmb h i)
    (hrep₁ : G₁.comap (restEmb h) ∈ canonicalReps (n - m))
    (hrep₂ : G₂.comap (restEmb h) ∈ canonicalReps (n - m))
    (hasym : IsAsymmetric (G₁.comap (restEmb h))) : G₁ = G₂ := by
  have hmaps : ∀ i : Fin m, φ (firstEmb h i) ∈ Set.range (firstEmb h) :=
    fun i ↦ ⟨i, (hfix i).symm⟩
  have hrest := eq_restEmb_of_iso_of_mapsFirst h φ hmaps hrep₁ hrep₂ hasym
  have hφ_id : ∀ v : Fin n, φ v = v := fun v ↦ by
    obtain ⟨s, rfl⟩ := (firstRestEquiv h).surjective v
    rcases s with i | y
    · rw [firstRestEquiv_inl]; exact hfix i
    · rw [firstRestEquiv_inr]; exact hrest y
  ext u v
  conv_rhs => rw [← hφ_id u, ← hφ_id v]
  exact φ.map_rel_iff.symm

/-! ### 1. Shared Labeled Tuple-Bound Lemma -/

private def splitOutElem {k : ℕ} (y₀ : Fin k) : Fin k ≃ {z : Fin k // z ≠ y₀} ⊕ Unit where
  toFun z := if hz : z = y₀ then Sum.inr () else Sum.inl ⟨z, hz⟩
  invFun := Sum.elim Subtype.val (fun _ ↦ y₀)
  left_inv z := by by_cases hz : z = y₀ <;> simp [hz]
  right_inv x := by
    rcases x with ⟨z, hz⟩ | ⟨⟩
    · simp [hz]
    · simp

private lemma splitOutElem_self {k : ℕ} (y₀ : Fin k) : splitOutElem y₀ y₀ = Sum.inr () := by
  simp [splitOutElem]

private lemma splitOutElem_of_ne {k : ℕ} {y₀ z : Fin k} (hz : z ≠ y₀) :
    splitOutElem y₀ z = Sum.inl ⟨z, hz⟩ := by
  simp [splitOutElem, hz]

private noncomputable def equivPredFin {m : ℕ} (i₀ : Fin m) :
    {i : Fin m // i ≠ i₀} ≃ Fin (m - 1) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin])

private lemma exists_not_mem_range_firstEmb {m n : ℕ} (h : m ≤ n) {Y : Fin m ↪ Fin n}
    (hne : Set.range Y ≠ Set.range (firstEmb h)) :
    ∃ (i₀ : Fin m) (y₀ : Fin (n - m)), Y i₀ = restEmb h y₀ := by
  classical
  have hex : ∃ i₀ : Fin m, Y i₀ ∉ Set.range (firstEmb h) := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ.image Y ⊆ Finset.univ.image (firstEmb h) := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨j, hj⟩ := hall i
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    have hcard : (Finset.univ.image (firstEmb h)).card ≤ (Finset.univ.image Y).card := by
      rw [Finset.card_image_of_injective _ (firstEmb h).injective,
        Finset.card_image_of_injective _ Y.injective]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    apply hne
    have hset : (↑(Finset.univ.image Y) : Set (Fin n)) =
        ↑(Finset.univ.image (firstEmb h)) := Finset.coe_inj.mpr heq
    ext w
    simpa [Set.mem_range] using Set.ext_iff.mp hset w
  obtain ⟨i₀, hi₀⟩ := hex
  rw [← Set.mem_compl_iff, ← range_restEmb_eq_compl h] at hi₀
  obtain ⟨y₀, hy₀⟩ := hi₀
  exact ⟨i₀, y₀, hy₀.symm⟩

/-- Auxiliary subset of graphs on `Fin n` having `(Q, Γ)`-switching tuple `firstEmb h` and
canonical asymmetric outside subgraph on `restEmb h`. -/
def SemiCalS {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m)) (n : ℕ) :
    Set (SimpleGraph (Fin n)) :=
  {G | ∃ h : m ≤ n,
    @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G (Classical.decRel G.Adj)
      Q Γ (firstEmb h) ∧
    G.comap (restEmb h) ∈ canonicalReps (n - m) ∧
    IsAsymmetric (G.comap (restEmb h))}

/-- Membership characterization for `SemiCalS`. -/
theorem mem_semiCalS_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    {n : ℕ} (G : SimpleGraph (Fin n)) [dG : DecidableRel G.Adj] :
    G ∈ SemiCalS Q Γ n ↔ ∃ h : m ≤ n,
      G.HasQGammaSwitchingTuple Q Γ (firstEmb h) ∧
      G.comap (restEmb h) ∈ canonicalReps (n - m) ∧
      IsAsymmetric (G.comap (restEmb h)) := by
  unfold SemiCalS
  rw [Set.mem_ofPred_eq]
  refine exists_congr fun h ↦ and_congr_left' ?_
  exact hasQGammaSwitchingTuple_congr_decidable G Q Γ (firstEmb h) _ dG

/-- Every graph in `calS Q Γ n` lies in `SemiCalS Q Γ n`. -/
theorem calS_subset_semiCalS {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    (n : ℕ) : calS Q Γ n ⊆ SemiCalS Q Γ n := by
  classical
  intro G hG
  obtain ⟨hGT, hrest⟩ := (mem_calS_iff Q Γ G).mp hG
  obtain ⟨h, hGX, hrep⟩ := (mem_calT_iff Q Γ G).mp hGT
  exact (mem_semiCalS_iff Q Γ G).mpr ⟨h, hGX, hrep, (hrest h).1⟩

/-- **Shared labeled tuple-bound lemma** (`SemiCalS` form): for `m < n`, `IsQSwitchingMatrix Q`,
`IsQSwitchingMatrix Q'`, and any `Γ, Γ₂ : SimpleGraph (Fin m)`, at most
`m * n ^ (m - 1) * |𝒯_{n-1}(Q, Γ)|` graphs `G ∈ SemiCalS Q Γ n` admit a `(Q', Γ₂)`-switching
tuple `Y` with `Set.range Y ≠ Set.range (firstEmb hm.le)`. -/
theorem card_semiCalS_exists_other_tuple_le {m n : ℕ} (hm : m < n)
    {Q Q' : Matrix (Fin m) (Fin m) ℝ} (hQ : IsQSwitchingMatrix Q)
    (hQ' : IsQSwitchingMatrix Q') (Γ Γ₂ : SimpleGraph (Fin m)) :
    Nat.card {G : SemiCalS Q Γ n // ∃ Y : Fin m ↪ Fin n,
      Set.range Y ≠ Set.range (firstEmb hm.le) ∧
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
        Q' Γ₂ Y} ≤
      m * n ^ (m - 1) * Nat.card (calT Q Γ (n - 1)) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : IsEmpty {G : SemiCalS Q Γ n // ∃ Y : Fin 0 ↪ Fin n,
        Set.range Y ≠ Set.range (firstEmb hm.le) ∧
        @SimpleGraph.HasQGammaSwitchingTuple (Fin 0) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
          Q' Γ₂ Y} := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨Y, hne, _⟩ := x.2
      apply hne
      ext w
      simp
    simp
  have hm_le : m ≤ n := hm.le
  have hm1 : m ≤ n - 1 := by omega
  let Dom := {G : SemiCalS Q Γ n // ∃ Y : Fin m ↪ Fin n,
    Set.range Y ≠ Set.range (firstEmb hm_le) ∧
    @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
      Q' Γ₂ Y}
  let Cod := calT Q Γ (n - 1) × Fin m × (Fin (m - 1) → Fin (n - 1))
  have hbuild : ∀ x : Dom, ∃ (B : calT Q Γ (n - 1)) (i₀ : Fin m)
      (Y' : Fin (m - 1) → Fin (n - 1)) (τ : Fin n ≃ Fin (n - 1) ⊕ Unit),
      (∀ i : Fin m, τ (firstEmb hm_le i) = Sum.inl (firstEmb hm1 i)) ∧
      (∀ u v : Fin (n - 1),
        (x.1.1.map τ.toEmbedding).Adj (Sum.inl u) (Sum.inl v) ↔ B.1.Adj u v) ∧
      ∃ Y : Fin m ↪ Fin n,
        @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ x.1.1
          (Classical.decRel x.1.1.Adj) Q' Γ₂ Y ∧
        ∀ i : Fin m, τ (Y i) =
          if hi : i = i₀ then Sum.inr () else Sum.inl (Y' (equivPredFin i₀ ⟨i, hi⟩)) := by
    intro x
    obtain ⟨h', hGX, hrep, _⟩ := (mem_semiCalS_iff Q Γ x.1.1).mp x.1.2
    rw [Subsingleton.elim h' hm_le] at hGX hrep
    obtain ⟨Y, hY_ne, hGY⟩ := x.2
    obtain ⟨i₀, y₀, hy₀⟩ := exists_not_mem_range_firstEmb hm_le hY_ne
    let e_rem : {z : Fin (n - m) // z ≠ y₀} ≃ Fin (n - 1 - m) :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Finset.filter_ne',
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Fintype.card_fin]
        omega)
    let C := x.1.1.comap (restEmb hm_le)
    let C_minus : SimpleGraph (Fin (n - 1 - m)) :=
      C.comap (e_rem.symm.toEmbedding.trans (Function.Embedding.subtype _))
    let q₀ : SimpleGraph.UnlabeledGraph (n - 1 - m) := Quotient.mk _ C_minus
    let B₀ := q₀.out
    obtain ⟨ρ, hρ⟩ := (SimpleGraph.isoSetoid_iff_exists_perm_map C_minus B₀).mp
      (Quotient.exact (Quotient.out_eq q₀).symm)
    let σ : {z : Fin (n - m) // z ≠ y₀} ≃ Fin (n - 1 - m) := e_rem.trans ρ
    let τ : Fin n ≃ Fin (n - 1) ⊕ Unit :=
      ((firstRestEquiv hm_le).symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin m))
          ((splitOutElem y₀).trans (Equiv.sumCongr σ (Equiv.refl Unit))))).trans
        ((Equiv.sumAssoc (Fin m) (Fin (n - 1 - m)) Unit).symm.trans
          (Equiv.sumCongr (firstRestEquiv hm1) (Equiv.refl Unit)))
    have hτ_first : ∀ i : Fin m, τ (firstEmb hm_le i) = Sum.inl (firstEmb hm1 i) := fun i ↦ by
      simp [τ, firstRestEquiv_symm_firstEmb]
    have hτ_y₀ : τ (restEmb hm_le y₀) = Sum.inr () := by
      simp [τ, firstRestEquiv_symm_restEmb, splitOutElem_self]
    have hτ_rest : ∀ z : {z : Fin (n - m) // z ≠ y₀},
        τ (restEmb hm_le z.1) = Sum.inl (restEmb hm1 (σ z)) := fun z ↦ by
      simp [τ, firstRestEquiv_symm_restEmb, splitOutElem_of_ne z.2, σ]
    let H : SimpleGraph (Fin (n - 1) ⊕ Unit) := x.1.1.map τ.toEmbedding
    let B : SimpleGraph (Fin (n - 1)) := H.comap Function.Embedding.inl
    have hB_first : B.comap (firstEmb hm1) = Γ := by
      ext i j
      change H.Adj (Sum.inl (firstEmb hm1 i)) (Sum.inl (firstEmb hm1 j)) ↔ Γ.Adj i j
      rw [← hτ_first i, ← hτ_first j]
      have hmap : H.Adj (τ (firstEmb hm_le i)) (τ (firstEmb hm_le j)) ↔
          x.1.1.Adj (firstEmb hm_le i) (firstEmb hm_le j) := SimpleGraph.map_adj_apply
      rw [hmap]
      change (x.1.1.comap (firstEmb hm_le)).Adj i j ↔ Γ.Adj i j
      rw [hGX.1]
    have hB_rest : B.comap (restEmb hm1) = B₀ := by
      ext u₁ u₂
      let z₁ : {z : Fin (n - m) // z ≠ y₀} := σ.symm u₁
      let z₂ : {z : Fin (n - m) // z ≠ y₀} := σ.symm u₂
      have hu₁ : Sum.inl (restEmb hm1 u₁) = τ (restEmb hm_le z₁.1) := by
        rw [hτ_rest z₁]; simp [z₁]
      have hu₂ : Sum.inl (restEmb hm1 u₂) = τ (restEmb hm_le z₂.1) := by
        rw [hτ_rest z₂]; simp [z₂]
      change H.Adj (Sum.inl (restEmb hm1 u₁)) (Sum.inl (restEmb hm1 u₂)) ↔ B₀.Adj u₁ u₂
      rw [hu₁, hu₂]
      have hmap : H.Adj (τ (restEmb hm_le z₁.1)) (τ (restEmb hm_le z₂.1)) ↔
          x.1.1.Adj (restEmb hm_le z₁.1) (restEmb hm_le z₂.1) := SimpleGraph.map_adj_apply
      rw [hmap, ← hρ]
      have hcm : (C_minus.map ρ.toEmbedding).Adj (ρ (e_rem z₁)) (ρ (e_rem z₂)) ↔
          C_minus.Adj (e_rem z₁) (e_rem z₂) := SimpleGraph.map_adj_apply
      have he1 : ρ (e_rem z₁) = u₁ := by simp [z₁, σ]
      have he2 : ρ (e_rem z₂) = u₂ := by simp [z₂, σ]
      rw [← he1, ← he2, hcm]
      change C.Adj z₁.1 z₂.1 ↔ C.Adj (e_rem.symm (e_rem z₁)).1 (e_rem.symm (e_rem z₂)).1
      simp
    have hB_mem : B ∈ calT Q Γ (n - 1) := by
      rw [mem_calT_iff]
      refine ⟨hm1, ⟨hB_first, ?_, fun w hw ↦ ?_⟩, ?_⟩
      · have hadj : (B.comap (firstEmb hm1)).adjMatrix ℝ =
            (x.1.1.comap (firstEmb hm_le)).adjMatrix ℝ := by
          ext i j; simp [SimpleGraph.adjMatrix_apply, hB_first, hGX.1]
        rw [Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def, hadj,
          ← Matrix.switchedAdjMatrix_def, ← Matrix.isSwitchingGraph_iff]
        exact hGX.2.1
      · rw [← Set.mem_compl_iff, ← range_restEmb_eq_compl hm1] at hw
        obtain ⟨u, rfl⟩ := hw
        let z : {z : Fin (n - m) // z ≠ y₀} := σ.symm u
        have hu : Sum.inl (restEmb hm1 u) = τ (restEmb hm_le z.1) := by
          rw [hτ_rest z]; simp [z]
        have hvec : (fun i ↦ if B.Adj (firstEmb hm1 i) (restEmb hm1 u) then (1 : ℝ) else 0) =
            outsideVec hm_le x.1.1 z.1 := by
          ext i
          rw [outsideVec_apply]
          have hadj : B.Adj (firstEmb hm1 i) (restEmb hm1 u) ↔
              x.1.1.Adj (firstEmb hm_le i) (restEmb hm_le z.1) := by
            change H.Adj (Sum.inl (firstEmb hm1 i)) (Sum.inl (restEmb hm1 u)) ↔ _
            rw [← hτ_first i, hu]
            exact SimpleGraph.map_adj_apply
          exact if_congr hadj rfl rfl
        rw [hvec]
        exact outsideVec_mem_respectingVecs hm_le hGX z.1
      · rw [hB_rest]
        exact out_mem_canonicalReps q₀
    have hY_ne_inr : ∀ k : Fin (m - 1), ∃ u : Fin (n - 1),
        τ (Y ((equivPredFin i₀).symm k).1) = Sum.inl u := fun k ↦ by
      let i := (equivPredFin i₀).symm k
      rcases hval : τ (Y i.1) with u | ⟨⟩
      · exact ⟨u, rfl⟩
      · exfalso
        have heq : τ (Y i.1) = τ (restEmb hm_le y₀) := hval.trans hτ_y₀.symm
        exact i.2 (Y.injective ((τ.injective heq).trans hy₀.symm))
    let Y' : Fin (m - 1) → Fin (n - 1) := fun k ↦ (hY_ne_inr k).choose
    refine ⟨⟨B, hB_mem⟩, i₀, Y', τ, hτ_first, fun u v ↦ Iff.rfl, Y, hGY, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi
      rw [hy₀, hτ_y₀]
      simp
    · split_ifs
      have hspec := (hY_ne_inr (equivPredFin i₀ ⟨i, hi⟩)).choose_spec
      simpa [Y'] using hspec
  let F : Dom → Cod := fun x ↦
    ⟨(hbuild x).choose, (hbuild x).choose_spec.choose, (hbuild x).choose_spec.choose_spec.choose⟩
  have hF_inj : Function.Injective F := fun x₁ x₂ hEq ↦ by
    have hB_eq : (hbuild x₁).choose = (hbuild x₂).choose := congrArg Prod.fst hEq
    have hi₀_eq : (hbuild x₁).choose_spec.choose = (hbuild x₂).choose_spec.choose :=
      congrArg (fun p : Cod ↦ p.2.1) hEq
    have hY'_eq : (hbuild x₁).choose_spec.choose_spec.choose =
        (hbuild x₂).choose_spec.choose_spec.choose :=
      congrArg (fun p : Cod ↦ p.2.2) hEq
    let B₁ := (hbuild x₁).choose
    let i₀ := (hbuild x₁).choose_spec.choose
    let Y'₁ := (hbuild x₁).choose_spec.choose_spec.choose
    let τ₁ := (hbuild x₁).choose_spec.choose_spec.choose_spec.choose
    have hτ₁_first := (hbuild x₁).choose_spec.choose_spec.choose_spec.choose_spec.1
    have hB₁_adj := (hbuild x₁).choose_spec.choose_spec.choose_spec.choose_spec.2.1
    obtain ⟨Y₁, hGY₁, hτ₁_Y⟩ := (hbuild x₁).choose_spec.choose_spec.choose_spec.choose_spec.2.2
    let B₂ := (hbuild x₂).choose
    let i₀₂ := (hbuild x₂).choose_spec.choose
    let Y'₂ := (hbuild x₂).choose_spec.choose_spec.choose
    let τ₂ := (hbuild x₂).choose_spec.choose_spec.choose_spec.choose
    have hτ₂_first := (hbuild x₂).choose_spec.choose_spec.choose_spec.choose_spec.1
    have hB₂_adj := (hbuild x₂).choose_spec.choose_spec.choose_spec.choose_spec.2.1
    obtain ⟨Y₂, hGY₂, hτ₂_Y⟩ := (hbuild x₂).choose_spec.choose_spec.choose_spec.choose_spec.2.2
    let H₁ : SimpleGraph (Fin (n - 1) ⊕ Unit) := x₁.1.1.map τ₁.toEmbedding
    let H₂ : SimpleGraph (Fin (n - 1) ⊕ Unit) := x₂.1.1.map τ₂.toEmbedding
    let X_H₁ : Fin m ↪ Fin (n - 1) ⊕ Unit := Y₁.trans τ₁.toEmbedding
    let X_H₂ : Fin m ↪ Fin (n - 1) ⊕ Unit := Y₂.trans τ₂.toEmbedding
    have hX_eq : X_H₁ = X_H₂ := by
      ext i
      change τ₁ (Y₁ i) = τ₂ (Y₂ i)
      rw [hτ₁_Y i, hτ₂_Y i]
      have hcast : ∀ (j₁ j₂ : Fin m) (W₁ W₂ : Fin (m - 1) → Fin (n - 1)),
          j₁ = j₂ → W₁ = W₂ →
          (if hi : i = j₁ then (Sum.inr () : Fin (n - 1) ⊕ Unit)
            else Sum.inl (W₁ (equivPredFin j₁ ⟨i, hi⟩))) =
          (if hi : i = j₂ then (Sum.inr () : Fin (n - 1) ⊕ Unit)
            else Sum.inl (W₂ (equivPredFin j₂ ⟨i, hi⟩))) := by
        rintro j₁ _ W₁ _ rfl rfl; rfl
      exact hcast i₀ i₀₂ Y'₁ Y'₂ hi₀_eq hY'_eq
    have hH₁_tup : @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin (n - 1) ⊕ Unit) _ H₁
        (Classical.decRel H₁.Adj) Q' Γ₂ X_H₁ :=
      (hasQGammaSwitchingTuple_congr_decidable H₁ Q' Γ₂ X_H₁ _ _).mp
        (Iso.hasQGammaSwitchingTuple_comp (SimpleGraph.Iso.map τ₁ x₁.1.1) Q' Γ₂ Y₁ hGY₁)
    have hH₂_tup : @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin (n - 1) ⊕ Unit) _ H₂
        (Classical.decRel H₂.Adj) Q' Γ₂ X_H₁ := by
      rw [hX_eq]
      exact (hasQGammaSwitchingTuple_congr_decidable H₂ Q' Γ₂ X_H₂ _ _).mp
        (Iso.hasQGammaSwitchingTuple_comp (SimpleGraph.Iso.map τ₂ x₂.1.1) Q' Γ₂ Y₂ hGY₂)
    have hX_i₀ : X_H₁ i₀ = Sum.inr () := by
      change τ₁ (Y₁ i₀) = Sum.inr ()
      rw [hτ₁_Y i₀]
      exact dite_eq_left_iff.mpr (fun hne ↦ False.elim (hne rfl))
    have hout : ∀ u v : Fin (n - 1) ⊕ Unit, u ≠ X_H₁ i₀ → v ≠ X_H₁ i₀ →
        (H₁.Adj u v ↔ H₂.Adj u v) := fun u v hu hv ↦ by
      rw [hX_i₀] at hu hv
      rcases u with u' | ⟨⟩
      · rcases v with v' | ⟨⟩
        · rw [hB₁_adj u' v', hB₂_adj u' v', hB_eq]
        · exact False.elim (hv rfl)
      · exact False.elim (hu rfl)
    have hH_eq : H₁ = H₂ :=
      eq_of_hasQGammaSwitchingTuple_eq_outside hQ' i₀ hout hH₁_tup hH₂_tup
    let φ : x₁.1.1 ≃g x₂.1.1 :=
      (SimpleGraph.Iso.map τ₁ x₁.1.1).trans
        ({ toEquiv := Equiv.refl _
           map_rel_iff' := fun {a b} ↦ by rw [hH_eq]; rfl } : H₁ ≃g H₂) |>.trans
        (SimpleGraph.Iso.map τ₂ x₂.1.1).symm
    have hφ_fix : ∀ i : Fin m, φ (firstEmb hm_le i) = firstEmb hm_le i := fun i ↦ by
      change τ₂.symm (τ₁ (firstEmb hm_le i)) = firstEmb hm_le i
      rw [hτ₁_first i, ← hτ₂_first i, τ₂.symm_apply_apply]
    obtain ⟨h₁', _, hrep₁, hasym₁⟩ := (mem_semiCalS_iff Q Γ x₁.1.1).mp x₁.1.2
    obtain ⟨h₂', _, hrep₂, _⟩ := (mem_semiCalS_iff Q Γ x₂.1.1).mp x₂.1.2
    rw [Subsingleton.elim h₁' hm_le] at hrep₁ hasym₁
    rw [Subsingleton.elim h₂' hm_le] at hrep₂
    have hG_eq : x₁.1.1 = x₂.1.1 :=
      eq_of_iso_of_firstEmb_of_canonicalReps_asymmetric hm_le φ hφ_fix hrep₁ hrep₂ hasym₁
    exact Subtype.ext (Subtype.ext hG_eq)
  have hcard_cod : Nat.card Cod ≤ m * n ^ (m - 1) * Nat.card (calT Q Γ (n - 1)) := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin,
      Nat.card_eq_fintype_card (α := Fin (m - 1)), Fintype.card_fin,
      Nat.card_eq_fintype_card (α := Fin (n - 1)), Fintype.card_fin]
    have hpow : (n - 1) ^ (m - 1) ≤ n ^ (m - 1) := Nat.pow_le_pow_left (Nat.sub_le n 1) (m - 1)
    calc Nat.card (calT Q Γ (n - 1)) * (m * (n - 1) ^ (m - 1))
        = m * (n - 1) ^ (m - 1) * Nat.card (calT Q Γ (n - 1)) := by ring
      _ ≤ m * n ^ (m - 1) * Nat.card (calT Q Γ (n - 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m hpow)
  exact (Nat.card_le_card_of_injective F hF_inj).trans hcard_cod

/-- **Shared labeled tuple-bound lemma** (`calS` form): for `m < n`, `IsQSwitchingMatrix Q`,
`IsQSwitchingMatrix Q'`, and any `Γ, Γ₂ : SimpleGraph (Fin m)`, at most
`m * n ^ (m - 1) * |𝒯_{n-1}(Q, Γ)|` graphs `G ∈ calS Q Γ n` admit a `(Q', Γ₂)`-switching tuple
`Y` with `Set.range Y ≠ Set.range (firstEmb hm.le)`. -/
theorem card_calS_exists_other_tuple_le {m n : ℕ} (hm : m < n)
    {Q Q' : Matrix (Fin m) (Fin m) ℝ} (hQ : IsQSwitchingMatrix Q)
    (hQ' : IsQSwitchingMatrix Q') (Γ Γ₂ : SimpleGraph (Fin m)) :
    Nat.card {G : calS Q Γ n // ∃ Y : Fin m ↪ Fin n,
      Set.range Y ≠ Set.range (firstEmb hm.le) ∧
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
        Q' Γ₂ Y} ≤
      m * n ^ (m - 1) * Nat.card (calT Q Γ (n - 1)) := by
  let f : {G : calS Q Γ n // ∃ Y : Fin m ↪ Fin n,
      Set.range Y ≠ Set.range (firstEmb hm.le) ∧
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
        Q' Γ₂ Y} →
    {G : SemiCalS Q Γ n // ∃ Y : Fin m ↪ Fin n,
      Set.range Y ≠ Set.range (firstEmb hm.le) ∧
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
        Q' Γ₂ Y} :=
    fun x ↦ ⟨⟨x.1.1, calS_subset_semiCalS Q Γ n x.1.2⟩, x.2⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ hEq ↦
    Subtype.ext (Subtype.ext (by dsimp only [f] at hEq; exact Subtype.mk.inj (Subtype.mk.inj hEq)))
  exact (Nat.card_le_card_of_injective f hf_inj).trans
    (card_semiCalS_exists_other_tuple_le hm hQ hQ' Γ Γ₂)

/-- Switched-graph variant of the labeled tuple bound: at most `m * n ^ (m - 1) * |𝒯_{n-1}(Q, Γ)|`
graphs `G ∈ calS Q Γ n` have a switched graph `G.qSwitch Q (firstEmb hm.le)` admitting a
`(Q, Γ)`-switching tuple `Y` with `Set.range Y ≠ Set.range (firstEmb hm.le)`. -/
theorem card_calS_exists_switched_other_tuple_le {m n : ℕ} (hm : m < n)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : IsQSwitchingMatrix Q)
    {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    Nat.card {G : calS Q Γ n // ∃ Y : Fin m ↪ Fin n,
      Set.range Y ≠ Set.range (firstEmb hm.le) ∧
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _
        (@SimpleGraph.qSwitch (Fin m) (Fin n) _ _ G.1 (Classical.decRel G.1.Adj) Q (firstEmb hm.le))
        (Classical.decRel _) Q Γ Y} ≤
      m * n ^ (m - 1) * Nat.card (calT Q Γ (n - 1)) := by
  classical
  have hΓ_sw : Matrix.IsSwitchingGraph Q Γ := (mem_switchingGraphs_iff Q Γ).mp hΓ
  let Γ' : SimpleGraph (Fin m) := hΓ_sw.toGraph
  have hQ_t : IsQSwitchingMatrix Qᵀ :=
    (isQSwitchingMatrix_iff Qᵀ).mpr
      ⟨(Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mpr
        (by
          rw [Matrix.transpose_transpose]
          exact (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ.mem_orthogonalGroup),
        (Matrix.hasNoIntegralCols_iff_transpose hQ.mem_orthogonalGroup).mp hQ.hasNoIntegralCols⟩
  have hΓ' : Γ' ∈ switchingGraphs Qᵀ :=
    isSwitchingGraph_toGraph_mem_switchingGraphs_transpose hQ.mem_orthogonalGroup hΓ_sw
  let f : {G : calS Q Γ n // ∃ Y : Fin m ↪ Fin n,
      Set.range Y ≠ Set.range (firstEmb hm.le) ∧
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _
        (@SimpleGraph.qSwitch (Fin m) (Fin n) _ _ G.1 (Classical.decRel G.1.Adj) Q (firstEmb hm.le))
        (Classical.decRel _) Q Γ Y} →
    {H : SemiCalS Qᵀ Γ' n // ∃ Y : Fin m ↪ Fin n,
      Set.range Y ≠ Set.range (firstEmb hm.le) ∧
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ H.1 (Classical.decRel H.1.Adj)
        Q Γ Y} := fun x ↦
    let hGT := ((mem_calS_iff Q Γ x.1.1).mp x.1.2).1
    let hrest := ((mem_calS_iff Q Γ x.1.1).mp x.1.2).2
    let hGX : x.1.1.HasQGammaSwitchingTuple Q Γ (firstEmb hm.le) := by
      obtain ⟨h', h1, _⟩ := (mem_calT_iff Q Γ x.1.1).mp hGT
      rwa [Subsingleton.elim h' hm.le] at h1
    let hrep : x.1.1.comap (restEmb hm.le) ∈ canonicalReps (n - m) := by
      obtain ⟨h', _, h2⟩ := (mem_calT_iff Q Γ x.1.1).mp hGT
      rwa [Subsingleton.elim h' hm.le] at h2
    let hGX_iff := SimpleGraph.hasQGammaSwitchingTuple_iff.mp hGX
    let G' := x.1.1.qSwitch Q (firstEmb hm.le)
    let hG'_sw : G'.HasQSwitchingTuple Qᵀ (firstEmb hm.le) :=
      SimpleGraph.hasQSwitchingTuple_qSwitch_transpose hQ.mem_orthogonalGroup hGX_iff.2
    let hG'_com : G'.comap (firstEmb hm.le) = Γ' := by
      ext i j
      rw [SimpleGraph.comap_qSwitch_adj_iff]
      change i ≠ j ∧ Matrix.switchedAdjMatrix Q (x.1.1.comap (firstEmb hm.le)) i j = 1 ↔
        (Matrix.IsAdjMatrix.toGraph hΓ_sw).Adj i j
      rw [Matrix.IsAdjMatrix.toGraph_adj hΓ_sw i j]
      have hadj : (x.1.1.comap (firstEmb hm.le)).adjMatrix ℝ = Γ.adjMatrix ℝ := by
        ext a b; simp [SimpleGraph.adjMatrix_apply, hGX_iff.1]
      have hadj_sw : Matrix.switchedAdjMatrix Q (x.1.1.comap (firstEmb hm.le)) i j =
          Matrix.switchedAdjMatrix Q Γ i j := by
        simp only [Matrix.switchedAdjMatrix_def, hadj]
      rw [hadj_sw]
      refine ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨fun heq ↦ ?_, h1⟩⟩
      subst heq
      have h0 : ¬ (Matrix.IsAdjMatrix.toGraph hΓ_sw).Adj i i :=
        (Matrix.IsAdjMatrix.toGraph hΓ_sw).loopless.irrefl i
      have hne1 : Matrix.switchedAdjMatrix Q Γ i i ≠ 1 :=
        fun h1' ↦ h0 ((Matrix.IsAdjMatrix.toGraph_adj hΓ_sw i i).mpr h1')
      have hloop : Matrix.switchedAdjMatrix Q Γ i i = 0 :=
        (hΓ_sw.zero_or_one i i).resolve_right hne1
      linarith
    let hG'_rest : G'.comap (restEmb hm.le) = x.1.1.comap (restEmb hm.le) :=
      qSwitch_comap_restEmb hm.le x.1.1 Q
    let hH_semi : G' ∈ SemiCalS Qᵀ Γ' n :=
      (mem_semiCalS_iff Qᵀ Γ' G').mpr ⟨hm.le,
        SimpleGraph.hasQGammaSwitchingTuple_iff.mpr ⟨hG'_com, hG'_sw⟩,
        by rwa [hG'_rest], by rw [hG'_rest]; exact (hrest hm.le).1⟩
    ⟨⟨G', hH_semi⟩, x.2.choose, x.2.choose_spec.1,
      (hasQGammaSwitchingTuple_congr_decidable G' Q Γ x.2.choose _ _).mp x.2.choose_spec.2⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ hEq ↦ by
    have hG'_eq : x₁.1.1.qSwitch Q (firstEmb hm.le) = x₂.1.1.qSwitch Q (firstEmb hm.le) := by
      dsimp only [f] at hEq
      exact Subtype.mk.inj (Subtype.mk.inj hEq)
    obtain ⟨h₁', hGX₁, _⟩ := (mem_calT_iff Q Γ x₁.1.1).mp ((mem_calS_iff Q Γ x₁.1.1).mp x₁.1.2).1
    obtain ⟨h₂', hGX₂, _⟩ := (mem_calT_iff Q Γ x₂.1.1).mp ((mem_calS_iff Q Γ x₂.1.1).mp x₂.1.2).1
    rw [Subsingleton.elim h₁' hm.le] at hGX₁
    rw [Subsingleton.elim h₂' hm.le] at hGX₂
    have h1 := SimpleGraph.qSwitch_qSwitch_transpose hQ.mem_orthogonalGroup
      (SimpleGraph.hasQGammaSwitchingTuple_iff.mp hGX₁).2
    have h2 := SimpleGraph.qSwitch_qSwitch_transpose hQ.mem_orthogonalGroup
      (SimpleGraph.hasQGammaSwitchingTuple_iff.mp hGX₂).2
    have hG_eq : x₁.1.1 = x₂.1.1 := by
      rw [← h1]
      have hcongr := congrArg (fun H : SimpleGraph (Fin n) ↦
        @SimpleGraph.qSwitch (Fin m) (Fin n) _ _ H (Classical.decRel H.Adj) Qᵀ (firstEmb hm.le))
        hG'_eq
      exact hcongr.trans h2
    exact Subtype.ext (Subtype.ext hG_eq)
  have hm1 : m ≤ n - 1 := by omega
  have hT_eq : Nat.card (calT Qᵀ Γ' (n - 1)) = Nat.card (calT Q Γ (n - 1)) := by
    rw [card_calT hm1 hΓ', card_calT hm1 hΓ, card_respectingVecs_transpose hQ.mem_orthogonalGroup]
  exact (Nat.card_le_card_of_injective f hf_inj).trans
    ((card_semiCalS_exists_other_tuple_le hm hQ_t hQ Γ' Γ).trans (by rw [hT_eq]))

/-- The error bound `m * n ^ (m - 1) * |𝒯_{n-1}(Q, Γ)|` is little-o of
`|𝒱_Q|^(n - m) * g_{n - m}`. -/
theorem isLittleO_mul_pow_card_calT_pred_base {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    (fun n : ℕ ↦ (m : ℝ) * (n : ℝ) ^ (m - 1) * (Nat.card (calT Q Γ (n - 1)) : ℝ)) =o[atTop]
      fun n : ℕ ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let ob : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k.choose 2 / (k.factorial : ℝ)
  have hob_pos : ∀ k : ℕ, 0 < ob k := fun k ↦ by
    dsimp [ob]
    positivity
  have hsub1 : Tendsto (fun n : ℕ ↦ n - 1 - m) atTop atTop :=
    (Filter.tendsto_sub_atTop_nat (m + 1)).congr fun n ↦ by omega
  have h1 : (fun n : ℕ ↦ (SimpleGraph.unlabeledGraphCount (n - 1 - m) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ob (n - 1 - m)) :=
    nonisomorphic_graphs_asymptotic.comp_tendsto hsub1
  have h2 : (fun n : ℕ ↦ (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ob (n - m)) :=
    nonisomorphic_graphs_asymptotic.comp_tendsto (Filter.tendsto_sub_atTop_nat m)
  have hob_o : (fun n : ℕ ↦ (m : ℝ) * (n : ℝ) ^ (m - 1) * ob (n - 1 - m)) =o[atTop]
      (fun n : ℕ ↦ ob (n - m)) := by
    have hratio : Tendsto (fun n : ℕ ↦ (m : ℝ) * (n : ℝ) ^ (m - 1) * ob (n - 1 - m) / ob (n - m))
        atTop (nhds 0) := by
      have htend_r : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ m / (2 : ℝ) ^ r) atTop (nhds 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt m one_lt_two
      have htend_n : Tendsto (fun n : ℕ ↦
          ((m : ℝ) * 3 ^ (m - 1) * 2) * (((n - 1 - m : ℕ) : ℝ) ^ m / (2 : ℝ) ^ (n - 1 - m)))
          atTop (nhds 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (htend_r.comp hsub1).const_mul ((m : ℝ) * 3 ^ (m - 1) * 2)
      refine squeeze_zero' ?_ ?_ htend_n
      · filter_upwards with n
        have := hob_pos (n - 1 - m)
        have := hob_pos (n - m)
        positivity
      · filter_upwards [eventually_ge_atTop (2 * m + 1)] with n hn
        set r := n - 1 - m
        have hr_ge_m : m ≤ r := by omega
        have hr_ge_1 : 1 ≤ r := by omega
        have hnm : n - m = r + 1 := by omega
        have hn_eq : n = r + m + 1 := by omega
        have hchoose : (r + 1).choose 2 = r.choose 2 + r := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        have hfact : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have h2pow : (2 : ℝ) ^ (r + 1).choose 2 = (2 : ℝ) ^ r.choose 2 * (2 : ℝ) ^ r := by
          rw [hchoose, pow_add]
        have hob_div : ob r / ob (r + 1) = ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r := by
          dsimp [ob]
          have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          have h2c : (2 : ℝ) ^ r.choose 2 ≠ 0 := by positivity
          have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
          rw [hfact, h2pow]
          field_simp [hrf, h2c, h2r]
        have hn_le : (n : ℝ) ≤ 3 * (r : ℝ) := by
          have : n ≤ 3 * r := by omega
          exact_mod_cast this
        have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
          have : r + 1 ≤ 2 * r := by omega
          exact_mod_cast this
        have hpow_le : (n : ℝ) ^ (m - 1) ≤ (3 * (r : ℝ)) ^ (m - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le (m - 1)
        have hr_pow : (r : ℝ) ^ (m - 1) * (r : ℝ) = (r : ℝ) ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ]
        rw [hnm, mul_div_assoc, hob_div]
        calc (m : ℝ) * (n : ℝ) ^ (m - 1) * (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r)
            ≤ (m : ℝ) * (3 * (r : ℝ)) ^ (m - 1) * ((2 * (r : ℝ)) / (2 : ℝ) ^ r) := by
              gcongr
          _ = ((m : ℝ) * 3 ^ (m - 1) * 2) * ((r : ℝ) ^ (m - 1) * (r : ℝ) / (2 : ℝ) ^ r) := by
              rw [mul_pow]; ring
          _ = ((m : ℝ) * 3 ^ (m - 1) * 2) * ((r : ℝ) ^ m / (2 : ℝ) ^ r) := by
              rw [hr_pow]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [(tendsto_order.mp hratio).2 c hc] with n hn
    have hnn : 0 ≤ (m : ℝ) * (n : ℝ) ^ (m - 1) * ob (n - 1 - m) := by
      have := hob_pos (n - 1 - m); positivity
    have hpos : 0 < ob (n - m) := hob_pos (n - m)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hpos.le]
    exact (div_lt_iff₀ hpos).mp hn |>.le
  have hg_o : (fun n : ℕ ↦ (m : ℝ) * (n : ℝ) ^ (m - 1) *
      (SimpleGraph.unlabeledGraphCount (n - 1 - m) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)) := by
    have hmul_eq : (fun n : ℕ ↦ (m : ℝ) * (n : ℝ) ^ (m - 1) *
        (SimpleGraph.unlabeledGraphCount (n - 1 - m) : ℝ)) ~[atTop]
        (fun n : ℕ ↦ (m : ℝ) * (n : ℝ) ^ (m - 1) * ob (n - 1 - m)) :=
      (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (m : ℝ) * (n : ℝ) ^ (m - 1))).mul h1
    exact (hmul_eq.trans_isLittleO hob_o).trans_isEquivalent h2.symm
  have hV_ge1 : (1 : ℝ) ≤ (Nat.card Q.respectingVecs : ℝ) := by
    exact_mod_cast card_respectingVecs_pos Q
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Asymptotics.isLittleO_iff.mp hg_o hc, eventually_ge_atTop (m + 1)] with n hn hnm1
  have hm1 : m ≤ n - 1 := by omega
  have hT_eq : (Nat.card (calT Q Γ (n - 1)) : ℝ) =
      (Nat.card Q.respectingVecs : ℝ) ^ (n - 1 - m) *
        (SimpleGraph.unlabeledGraphCount (n - 1 - m) : ℝ) := by
    rw [card_calT hm1 hΓ, Nat.cast_mul, Nat.cast_pow]
  have hpow_le : (Nat.card Q.respectingVecs : ℝ) ^ (n - 1 - m) ≤
      (Nat.card Q.respectingVecs : ℝ) ^ (n - m) :=
    pow_le_pow_right₀ hV_ge1 (by omega)
  have hV_nn : 0 ≤ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) := by positivity
  have hg_nn : 0 ≤ (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := Nat.cast_nonneg _
  have hlhs_nn : 0 ≤ (m : ℝ) * (n : ℝ) ^ (m - 1) * (Nat.card (calT Q Γ (n - 1)) : ℝ) := by
    positivity
  have hgn_nn : 0 ≤ (m : ℝ) * (n : ℝ) ^ (m - 1) *
      (SimpleGraph.unlabeledGraphCount (n - 1 - m) : ℝ) := by positivity
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg (mul_nonneg hV_nn hg_nn), hT_eq]
  rw [Real.norm_of_nonneg hgn_nn, Real.norm_of_nonneg hg_nn] at hn
  calc (m : ℝ) * (n : ℝ) ^ (m - 1) *
        ((Nat.card Q.respectingVecs : ℝ) ^ (n - 1 - m) *
          (SimpleGraph.unlabeledGraphCount (n - 1 - m) : ℝ))
      ≤ (m : ℝ) * (n : ℝ) ^ (m - 1) *
          ((Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
            (SimpleGraph.unlabeledGraphCount (n - 1 - m) : ℝ)) := by gcongr
    _ = (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
          ((m : ℝ) * (n : ℝ) ^ (m - 1) *
            (SimpleGraph.unlabeledGraphCount (n - 1 - m) : ℝ)) := by ring
    _ ≤ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
          (c * (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)) :=
          mul_le_mul_of_nonneg_left hn hV_nn
    _ = c * ((Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
          (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)) := by ring

/-- The error bound `m * n ^ (m - 1) * |𝒯_{n-1}(Q, Γ)|` is little-o of `|𝒮_n(Q, Γ)|`. -/
theorem isLittleO_mul_pow_card_calT_pred_calS {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    (fun n : ℕ ↦ (m : ℝ) * (n : ℝ) ^ (m - 1) * (Nat.card (calT Q Γ (n - 1)) : ℝ)) =o[atTop]
      fun n : ℕ ↦ (Nat.card (calS Q Γ n) : ℝ) :=
  (isLittleO_mul_pow_card_calT_pred_base hΓ).trans_isEquivalent (isEquivalent_card_calS hΓ).symm

/-! ### 2. Lemma 13 (`lem:sizeS'`): Asymptotic Size of `calSPrime` -/

/-- **Lemma 13 (`\label{lem:sizeS'}`)**: `|𝒮'_n(Q, Γ)| ~ |𝒮_n(Q, Γ)|` as `n → ∞`. -/
theorem isEquivalent_card_calSPrime {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q) {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    (fun n ↦ (Nat.card (calSPrime Q Γ n) : ℝ)) ~[atTop]
      fun n ↦ (Nat.card (calS Q Γ n) : ℝ) := by
  classical
  have hdiff_o : ((fun n ↦ (Nat.card (calSPrime Q Γ n) : ℝ)) -
      (fun n ↦ (Nat.card (calS Q Γ n) : ℝ))) =o[atTop]
      fun n ↦ (Nat.card (calS Q Γ n) : ℝ) := by
    have herr_o := (isLittleO_mul_pow_card_calT_pred_calS hΓ).const_mul_left 2
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Asymptotics.isLittleO_iff.mp herr_o hc, eventually_ge_atTop (m + 1)]
      with n hn hnm1
    have hm : m < n := by omega
    have hsub : calSPrime Q Γ n ⊆ calS Q Γ n := calSPrime_subset_calS Q Γ n
    have hcard_le : Nat.card (calSPrime Q Γ n) ≤ Nat.card (calS Q Γ n) :=
      Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, hsub x.2⟩)
        (fun _ _ h ↦ Subtype.ext (by dsimp only at h; exact Subtype.mk.inj h))
    let Sfin := Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ calS Q Γ n)
    let Spfin := Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ calSPrime Q Γ n)
    have hSpS : Spfin ⊆ Sfin := fun G hG ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hG).2⟩
    have hsdiff_eq : Nat.card ↑(calS Q Γ n \ calSPrime Q Γ n) =
        Nat.card (calS Q Γ n) - Nat.card (calSPrime Q Γ n) := by
      have h1 : Nat.card ↑(calS Q Γ n \ calSPrime Q Γ n) = #(Sfin \ Spfin) := by
        rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
        congr 1; ext G; simp [Sfin, Spfin]
      have h2 : Nat.card (calS Q Γ n) = #Sfin := by
        rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
      have h3 : Nat.card (calSPrime Q Γ n) = #Spfin := by
        rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
      rw [h1, h2, h3, Finset.card_sdiff_of_subset hSpS]
    let Bad₁ := {G : calS Q Γ n // ∃ Y : Fin m ↪ Fin n,
      Set.range Y ≠ Set.range (firstEmb hm.le) ∧
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
        Q Γ Y}
    let Bad₂ := {G : calS Q Γ n // ∃ Y : Fin m ↪ Fin n,
      Set.range Y ≠ Set.range (firstEmb hm.le) ∧
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _
        (@SimpleGraph.qSwitch (Fin m) (Fin n) _ _ G.1 (Classical.decRel G.1.Adj) Q (firstEmb hm.le))
        (Classical.decRel _) Q Γ Y}
    have hsplit : ∀ G : ↑(calS Q Γ n \ calSPrime Q Γ n),
        (∃ Y : Fin m ↪ Fin n, Set.range Y ≠ Set.range (firstEmb hm.le) ∧
          @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1
            (Classical.decRel G.1.Adj) Q Γ Y) ∨
        (∃ Y : Fin m ↪ Fin n, Set.range Y ≠ Set.range (firstEmb hm.le) ∧
          @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _
            (@SimpleGraph.qSwitch (Fin m) (Fin n) _ _ G.1
              (Classical.decRel G.1.Adj) Q (firstEmb hm.le))
            (Classical.decRel _) Q Γ Y) := fun G ↦ by
      obtain ⟨hGS, hnotSp⟩ := G.2
      rw [mem_calSPrime_iff, not_and_or, not_and_or, not_not] at hnotSp
      rcases hnotSp with hno | hex | hnu
      · exact False.elim (hno hGS)
      · right
        rw [isExceptional_iff] at hex
        obtain ⟨h', S, hS_ne, hS_set⟩ := hex
        rw [Subsingleton.elim h' hm.le] at hS_ne hS_set
        rw [hasQGammaSwitchingSet_iff] at hS_set
        obtain ⟨Y, rfl, hGY⟩ := hS_set
        exact ⟨Y, hS_ne, hGY⟩
      · left
        rw [hasUniqueSwitching_def] at hnu
        push Not at hnu
        obtain ⟨h', S, hS_set, hS_ne⟩ := hnu
        rw [Subsingleton.elim h' hm.le] at hS_ne
        rw [hasQGammaSwitchingSet_iff] at hS_set
        obtain ⟨Y, rfl, hGY⟩ := hS_set
        exact ⟨Y, hS_ne, hGY⟩
    let inj : ↑(calS Q Γ n \ calSPrime Q Γ n) → Bad₁ ⊕ Bad₂ := fun G ↦
      if h1 : ∃ Y : Fin m ↪ Fin n, Set.range Y ≠ Set.range (firstEmb hm.le) ∧
          @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1
            (Classical.decRel G.1.Adj) Q Γ Y then
        Sum.inl ⟨⟨G.1, G.2.1⟩, h1⟩
      else
        Sum.inr ⟨⟨G.1, G.2.1⟩, (hsplit G).resolve_left h1⟩
    have hinj : Function.Injective inj := fun G₁ G₂ hEq ↦ by
      dsimp only [inj] at hEq
      split_ifs at hEq with h1 h2
      · exact Subtype.ext (Subtype.mk.inj (Subtype.mk.inj (Sum.inl.inj hEq)))
      · exact Subtype.ext (Subtype.mk.inj (Subtype.mk.inj (Sum.inr.inj hEq)))
    have hsdiff_le : Nat.card (calS Q Γ n) - Nat.card (calSPrime Q Γ n) ≤
        2 * (m * n ^ (m - 1) * Nat.card (calT Q Γ (n - 1))) := by
      rw [← hsdiff_eq]
      calc Nat.card ↑(calS Q Γ n \ calSPrime Q Γ n)
          ≤ Nat.card (Bad₁ ⊕ Bad₂) := Nat.card_le_card_of_injective inj hinj
        _ = Nat.card Bad₁ + Nat.card Bad₂ := Nat.card_sum
        _ ≤ m * n ^ (m - 1) * Nat.card (calT Q Γ (n - 1)) +
              m * n ^ (m - 1) * Nat.card (calT Q Γ (n - 1)) :=
            Nat.add_le_add (card_calS_exists_other_tuple_le hm hQ hQ Γ Γ)
              (card_calS_exists_switched_other_tuple_le hm hQ hΓ)
        _ = 2 * (m * n ^ (m - 1) * Nat.card (calT Q Γ (n - 1))) := by ring
    have hreal_le : (Nat.card (calS Q Γ n) : ℝ) - (Nat.card (calSPrime Q Γ n) : ℝ) ≤
        2 * ((m : ℝ) * (n : ℝ) ^ (m - 1) * (Nat.card (calT Q Γ (n - 1)) : ℝ)) := by
      have hcast : ((Nat.card (calS Q Γ n) - Nat.card (calSPrime Q Γ n) : ℕ) : ℝ) =
          (Nat.card (calS Q Γ n) : ℝ) - (Nat.card (calSPrime Q Γ n) : ℝ) :=
        Nat.cast_sub hcard_le
      have hle : ((Nat.card (calS Q Γ n) - Nat.card (calSPrime Q Γ n) : ℕ) : ℝ) ≤
          ((2 * (m * n ^ (m - 1) * Nat.card (calT Q Γ (n - 1))) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsdiff_le
      push_cast at hle
      rwa [hcast] at hle
    have hnorm : ‖((fun n ↦ (Nat.card (calSPrime Q Γ n) : ℝ)) -
        (fun n ↦ (Nat.card (calS Q Γ n) : ℝ))) n‖ =
        (Nat.card (calS Q Γ n) : ℝ) - (Nat.card (calSPrime Q Γ n) : ℝ) := by
      rw [Pi.sub_apply, Real.norm_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hcard_le)), neg_sub]
    have h2_nn : 0 ≤ 2 * ((m : ℝ) * (n : ℝ) ^ (m - 1) * (Nat.card (calT Q Γ (n - 1)) : ℝ)) := by
      positivity
    rw [Real.norm_of_nonneg h2_nn] at hn
    rw [hnorm]
    exact hreal_le.trans hn
  exact hdiff_o

/-- **Lemma 13 (`\label{lem:sizeS'}`)**:
`|𝒮'_n(Q, Γ)| ~ |𝒱_Q|^(n - m) * g_{n - m}` as `n → ∞`. -/
theorem isEquivalent_card_calSPrime_base {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q) {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    (fun n ↦ (Nat.card (calSPrime Q Γ n) : ℝ)) ~[atTop]
      fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) :=
  (isEquivalent_card_calSPrime hQ hΓ).trans (isEquivalent_card_calS hΓ)

/-! ### 3. Lemma 14 (`lem:isodoubless'`): Isomorphism Class Bound in `calSPrime` -/

/-- **Lemma 14 (`\label{lem:isodoubless'}`)**: each isomorphism class contains at most
`|\mathrm{Aut}_Q(\Gamma)|` elements in `\mathcal{S}_n'(Q, \Gamma)`. -/
theorem card_isoClass_calSPrime_le {m n : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} (G : calSPrime Q Γ n) :
    Nat.card {H : calSPrime Q Γ n // Nonempty (G.1 ≃g H.1)} ≤ Nat.card (Γ.autQ Q) := by
  classical
  obtain ⟨hGS, _, hG_uniq⟩ := (mem_calSPrime_iff Q Γ G.1).mp G.2
  obtain ⟨hGT, hG_rest⟩ := (mem_calS_iff Q Γ G.1).mp hGS
  obtain ⟨hm, hGX, hG_rep⟩ := (mem_calT_iff Q Γ G.1).mp hGT
  have hsurj : ∀ H : {H : calSPrime Q Γ n // Nonempty (G.1 ≃g H.1)},
      ∃ φ : Γ.autQ Q, G.1.map (permFirst hm φ.1.toEquiv).toEmbedding = H.1.1 := by
    rintro ⟨⟨H, hH_sp⟩, ⟨e⟩⟩
    obtain ⟨hHS, _, hH_uniq⟩ := (mem_calSPrime_iff Q Γ H).mp hH_sp
    obtain ⟨hHT, hH_rest⟩ := (mem_calS_iff Q Γ H).mp hHS
    obtain ⟨hm', hHX, hH_rep⟩ := (mem_calT_iff Q Γ H).mp hHT
    rw [Subsingleton.elim hm' hm] at hHX hH_rep
    have hH_tup : H.HasQGammaSwitchingTuple Q Γ ((firstEmb hm).trans e.toEquiv.toEmbedding) :=
      Iso.hasQGammaSwitchingTuple_comp e Q Γ (firstEmb hm) hGX
    have hrange_eq : Set.range ((firstEmb hm).trans e.toEquiv.toEmbedding) =
        Set.range (firstEmb hm) := by
      rw [hasUniqueSwitching_def] at hH_uniq
      apply hH_uniq hm
      rw [hasQGammaSwitchingSet_iff]
      exact ⟨(firstEmb hm).trans e.toEquiv.toEmbedding, rfl, hH_tup⟩
    have hmaps : ∀ i : Fin m, e (firstEmb hm i) ∈ Set.range (firstEmb hm) := fun i ↦ by
      rw [← hrange_eq]
      exact ⟨i, rfl⟩
    obtain ⟨α, hα⟩ := exists_perm_firstEmb_of_mapsFirst hm e hmaps
    have hrest_fix := eq_restEmb_of_iso_of_mapsFirst hm e hmaps hG_rep hH_rep (hG_rest hm).1
    let α_iso : Γ ≃g Γ :=
      { toEquiv := α
        map_rel_iff' := fun {i j} ↦ by
          have h1 : G.1.Adj (firstEmb hm i) (firstEmb hm j) ↔ Γ.Adj i j := by
            change (G.1.comap (firstEmb hm)).Adj i j ↔ Γ.Adj i j; rw [hGX.1]
          have h2 : H.Adj (firstEmb hm (α i)) (firstEmb hm (α j)) ↔ Γ.Adj (α i) (α j) := by
            change (H.comap (firstEmb hm)).Adj (α i) (α j) ↔ Γ.Adj (α i) (α j); rw [hHX.1]
          rw [← h2, ← hα i, ← hα j, e.map_rel_iff, h1] }
    have hα_aut : α_iso ∈ Γ.autQ Q := by
      rw [SimpleGraph.mem_autQ_iff_mapsTo]
      intro v hv
      obtain ⟨y, hy⟩ := (hG_rest hm).2 v hv
      have hvec : SimpleGraph.permVecAct α v = outsideVec hm H y := by
        ext i
        rw [SimpleGraph.permVecAct_apply, ← hy, outsideVec_apply, outsideVec_apply]
        have hadj : G.1.Adj (firstEmb hm (α⁻¹ i)) (restEmb hm y) ↔
            H.Adj (firstEmb hm i) (restEmb hm y) := by
          rw [← e.map_rel_iff, hα (α⁻¹ i), Equiv.Perm.inv_def, α.apply_symm_apply, hrest_fix y]
        exact if_congr hadj rfl rfl
      rw [hvec]
      exact outsideVec_mem_respectingVecs hm hHX y
    refine ⟨⟨α_iso, hα_aut⟩, ?_⟩
    have he_eq : ∀ w : Fin n, e w = permFirst hm α w := fun w ↦ by
      obtain ⟨s, rfl⟩ := (firstRestEquiv hm).surjective w
      rcases s with i | y
      · simp [hα i]
      · simp [hrest_fix y]
    ext u v
    have hu_eq : u = (permFirst hm α).toEmbedding ((permFirst hm α).symm u) := by simp
    have hv_eq : v = (permFirst hm α).toEmbedding ((permFirst hm α).symm v) := by simp
    conv_lhs => rw [hu_eq, hv_eq]
    rw [SimpleGraph.map_adj_apply]
    have hu : (permFirst hm α).symm u = e.symm u := by
      apply e.injective
      rw [e.apply_symm_apply, he_eq, Equiv.apply_symm_apply]
    have hv' : (permFirst hm α).symm v = e.symm v := by
      apply e.injective
      rw [e.apply_symm_apply, he_eq, Equiv.apply_symm_apply]
    rw [hu, hv', ← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
  let g : Γ.autQ Q → {H : calSPrime Q Γ n // Nonempty (G.1 ≃g H.1)} := fun φ ↦
    if h : ∃ H : {H : calSPrime Q Γ n // Nonempty (G.1 ≃g H.1)},
        G.1.map (permFirst hm φ.1.toEquiv).toEmbedding = H.1.1 then
      h.choose
    else
      ⟨G, ⟨SimpleGraph.Iso.refl⟩⟩
  have hg_surj : Function.Surjective g := fun H ↦ by
    obtain ⟨φ, hφ⟩ := hsurj H
    refine ⟨φ, ?_⟩
    have hex : ∃ H' : {H' : calSPrime Q Γ n // Nonempty (G.1 ≃g H'.1)},
        G.1.map (permFirst hm φ.1.toEquiv).toEmbedding = H'.1.1 := ⟨H, hφ⟩
    dsimp only [g]
    split_ifs
    exact Subtype.ext (Subtype.ext (hex.choose_spec.symm.trans hφ))
  have : Finite (Γ ≃g Γ) := Finite.of_injective _ RelIso.toEquiv_injective
  exact Nat.card_le_card_of_surjective g hg_surj

/-! ### 4. Lemma 15 (`lem:lowerbound`): Mate Dichotomy and Lower Bound -/

private lemma permMatrix_conj_apply {V : Type*} [Fintype V] [DecidableEq V]
    (α : Equiv.Perm V) (M : Matrix V V ℝ) (i j : V) :
    ((α.permMatrix ℝ)ᵀ * M * α.permMatrix ℝ) (α i) (α j) = M i j := by
  rw [Matrix.transpose_permMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · have h1 : (α⁻¹.permMatrix ℝ * M) (α i) j = M i j := by
      change (α⁻¹.permMatrix ℝ).mulVec (fun k ↦ M k j) (α i) = M i j
      rw [Matrix.permMatrix_mulVec]
      simp
    rw [h1]
    simp [Equiv.Perm.permMatrix]
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, hk]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))

/-- If `(Q, Γ)`-switching is switching-distinguishing, then no graph `G ∈ calSPrime Q Γ n` is
isomorphic to its `Q`-switch on `firstEmb h`. -/
theorem isEmpty_iso_qSwitch_of_mem_calSPrime {m n : ℕ} (h : m ≤ n)
    {Q : Matrix (Fin m) (Fin m) ℝ} {Γ : SimpleGraph (Fin m)} [DecidableRel Γ.Adj]
    (hswdist : SimpleGraph.IsSwitchingDistinguishing Q Γ) {G : SimpleGraph (Fin n)}
    (hG : G ∈ calSPrime Q Γ n) :
    IsEmpty (G ≃g @SimpleGraph.qSwitch (Fin m) (Fin n) _ _ G (Classical.decRel G.Adj)
      Q (firstEmb h)) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨hGS, hG_noex, _⟩ := (mem_calSPrime_iff Q Γ G).mp hG
  obtain ⟨hGT, hG_rest⟩ := (mem_calS_iff Q Γ G).mp hGS
  obtain ⟨h', hGX, hG_rep⟩ := (mem_calT_iff Q Γ G).mp hGT
  rw [Subsingleton.elim h' h] at hGX hG_rep
  let G' := G.qSwitch Q (firstEmb h)
  have he' : G ≃g G' := e
  have hG'_tup : G'.HasQGammaSwitchingTuple Q Γ ((firstEmb h).trans he'.toEquiv.toEmbedding) :=
    Iso.hasQGammaSwitchingTuple_comp he' Q Γ (firstEmb h) hGX
  have hrange_eq : Set.range ((firstEmb h).trans he'.toEquiv.toEmbedding) =
      Set.range (firstEmb h) := by
    by_contra hne
    apply hG_noex
    rw [isExceptional_iff]
    refine ⟨h, Set.range ((firstEmb h).trans he'.toEquiv.toEmbedding), hne, ?_⟩
    rw [hasQGammaSwitchingSet_iff]
    exact ⟨(firstEmb h).trans he'.toEquiv.toEmbedding, rfl, hG'_tup⟩
  have hmaps : ∀ i : Fin m, he' (firstEmb h i) ∈ Set.range (firstEmb h) := fun i ↦ by
    rw [← hrange_eq]
    exact ⟨i, rfl⟩
  obtain ⟨α, hα⟩ := exists_perm_firstEmb_of_mapsFirst h he' hmaps
  have hG'_rest : G'.comap (restEmb h) = G.comap (restEmb h) := qSwitch_comap_restEmb h G Q
  have hrest_fix := eq_restEmb_of_iso_of_mapsFirst h he' hmaps hG_rep
    (by rwa [hG'_rest]) (hG_rest h).1
  apply hswdist
  refine ⟨α, ?_, ?_⟩
  · ext x y
    obtain ⟨i, rfl⟩ := α.surjective x
    obtain ⟨j, rfl⟩ := α.surjective y
    rw [permMatrix_conj_apply]
    have hGij : G.Adj (firstEmb h i) (firstEmb h j) ↔ Γ.Adj i j := by
      change (G.comap (firstEmb h)).Adj i j ↔ Γ.Adj i j; rw [hGX.1]
    have hG'ij : (G'.comap (firstEmb h)).Adj (α i) (α j) ↔ Γ.Adj i j := by
      change G'.Adj (firstEmb h (α i)) (firstEmb h (α j)) ↔ Γ.Adj i j
      rw [← hα i, ← hα j, he'.map_rel_iff, hGij]
    have hsw_graph : Matrix.IsSwitchingGraph Q Γ := by
      have hadj : (G.comap (firstEmb h)).adjMatrix ℝ = Γ.adjMatrix ℝ := by
        ext a b; simp [SimpleGraph.adjMatrix_apply, hGX.1]
      rw [Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def, ← hadj,
        ← Matrix.switchedAdjMatrix_def, ← Matrix.isSwitchingGraph_iff]
      exact hGX.2.1
    have hsw_iff : Matrix.switchedAdjMatrix Q Γ (α i) (α j) = 1 ↔ Γ.Adj i j := by
      rw [← hG'ij, SimpleGraph.comap_qSwitch_adj_iff]
      have hadj : (G.comap (firstEmb h)).adjMatrix ℝ = Γ.adjMatrix ℝ := by
        ext a b; simp [SimpleGraph.adjMatrix_apply, hGX.1]
      have hadj_sw : Matrix.switchedAdjMatrix Q (G.comap (firstEmb h)) (α i) (α j) =
          Matrix.switchedAdjMatrix Q Γ (α i) (α j) := by
        simp only [Matrix.switchedAdjMatrix_def, hadj]
      rw [hadj_sw]
      refine ⟨fun h1 ↦ ⟨fun heq ↦ ?_, h1⟩, fun h1 ↦ h1.2⟩
      have hij : i = j := α.injective heq
      subst hij
      have h0 : ¬ (Matrix.IsAdjMatrix.toGraph hsw_graph).Adj (α i) (α i) :=
        (Matrix.IsAdjMatrix.toGraph hsw_graph).loopless.irrefl (α i)
      have hne1 : Matrix.switchedAdjMatrix Q Γ (α i) (α i) ≠ 1 :=
        fun h1' ↦ h0 ((Matrix.IsAdjMatrix.toGraph_adj hsw_graph (α i) (α i)).mpr h1')
      have hloop : Matrix.switchedAdjMatrix Q Γ (α i) (α i) = 0 :=
        (hsw_graph.zero_or_one (α i) (α i)).resolve_right hne1
      linarith
    rw [SimpleGraph.adjMatrix_apply]
    by_cases hΓ : Γ.Adj i j
    · rw [ite_eq_left_iff.mpr (fun hna ↦ False.elim (hna hΓ)), (hsw_iff.mpr hΓ).symm]
    · rw [ite_eq_right_iff.mpr (absurd · hΓ)]
      have hne1 : Matrix.switchedAdjMatrix Q Γ (α i) (α j) ≠ 1 := fun h1 ↦ hΓ (hsw_iff.mp h1)
      exact ((hsw_graph.zero_or_one (α i) (α j)).resolve_right hne1).symm
  · intro v hv i
    obtain ⟨y, hy⟩ := (hG_rest h).2 v hv
    have hy_not : restEmb h y ∉ Set.range (firstEmb h) :=
      Set.disjoint_right.mp (disjoint_range_firstEmb_restEmb h) ⟨y, rfl⟩
    have hadj : G.Adj (firstEmb h i) (restEmb h y) ↔ G'.Adj (firstEmb h (α i)) (restEmb h y) := by
      rw [← he'.map_rel_iff, hα i, hrest_fix y]
    rw [SimpleGraph.qSwitch_adj_tuple_outside G Q (firstEmb h) (α i) hy_not] at hadj
    have hvec_eq : (fun k ↦ if G.Adj (firstEmb h k) (restEmb h y) then (1 : ℝ) else 0) = v := by
      rw [← hy]
      ext k
      exact (outsideVec_apply h G y k).symm
    rw [hvec_eq] at hadj
    rcases hv.1 i with hv0 | hv1 <;> rcases hv.2 (α i) with hq0 | hq1
    · rw [hv0, hq0]
    · exfalso
      have h1 : G.Adj (firstEmb h i) (restEmb h y) := hadj.mpr hq1
      have hvi1 : v i = 1 := by
        rw [← hy, outsideVec_apply]
        exact ite_eq_left_iff.mpr (fun hna ↦ False.elim (hna h1))
      linarith
    · exfalso
      have h1 : G.Adj (firstEmb h i) (restEmb h y) := by
        by_contra hna
        have hvi0 : v i = 0 := by
          rw [← hy, outsideVec_apply]
          exact ite_eq_right_iff.mpr (fun ha ↦ False.elim (hna ha))
        linarith
      have hq1 := hadj.mp h1
      linarith
    · rw [hv1, hq1]

/-- Every graph in `calSPrime Q Γ n` (`m ≤ n`) has a cospectral mate via `(Q, Γ)`-switching
whenever `Q` is orthogonal and `(Q, Γ)`-switching is switching-distinguishing. -/
theorem hasCospectralMateViaQGamma_of_mem_calSPrime {m n : ℕ} (h : m ≤ n)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : IsQSwitchingMatrix Q)
    {Γ : SimpleGraph (Fin m)} [DecidableRel Γ.Adj]
    (hswdist : SimpleGraph.IsSwitchingDistinguishing Q Γ)
    {G : SimpleGraph (Fin n)} (hG : G ∈ calSPrime Q Γ n) :
    HasCospectralMateViaQGamma G Q Γ := by
  classical
  rw [hasCospectralMateViaQGamma_iff_isEmpty_iso G hQ.mem_orthogonalGroup Γ]
  obtain ⟨h', hGX, _⟩ := (mem_calT_iff Q Γ G).mp
    ((mem_calS_iff Q Γ G).mp ((mem_calSPrime_iff Q Γ G).mp hG).1).1
  rw [Subsingleton.elim h' h] at hGX
  exact ⟨firstEmb h, hGX, isEmpty_iso_qSwitch_of_mem_calSPrime h hswdist hG⟩

/-- `(Q, Γ)`-switching produces at least one cospectral mate if and only if it is
switching-distinguishing. -/
theorem exists_mate_iff_isSwitchingDistinguishing {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q) {Γ : SimpleGraph (Fin m)} [DecidableRel Γ.Adj]
    (hΓ : Γ ∈ switchingGraphs Q) :
    (∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ) ↔
      SimpleGraph.IsSwitchingDistinguishing Q Γ := by
  classical
  refine ⟨fun ⟨_, _, hmate⟩ ↦ isSwitchingDistinguishing_of_produces_mate hmate, fun hswdist ↦ ?_⟩
  have heq := isEquivalent_card_calSPrime_base hQ hΓ
  have hpos_base := base_asymp_pos Q
  have ho_half := Asymptotics.isLittleO_iff.mp heq (by norm_num : (0 : ℝ) < 1 / 2)
  have hev_pos : ∀ᶠ n in atTop, 0 < Nat.card (calSPrime Q Γ n) := by
    filter_upwards [ho_half, hpos_base, eventually_ge_atTop m] with n hn hbn _
    have hbn_nn : 0 ≤ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := hbn.le
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hbn_nn] at hn
    have hgt : (0 : ℝ) < (Nat.card (calSPrime Q Γ n) : ℝ) := by
      linarith [neg_le_of_abs_le hn]
    exact Nat.cast_pos.mp hgt
  obtain ⟨n, hnm, hcard⟩ := (eventually_ge_atTop m |>.and hev_pos).exists
  obtain ⟨⟨G, hG⟩⟩ := (Nat.card_pos_iff.mp hcard).1
  exact ⟨n, G, hasCospectralMateViaQGamma_of_mem_calSPrime hnm hQ hswdist hG⟩

/-- **Lemma 15 (`\label{lem:lowerbound}`, switching-distinguishing form)**: when
`(Q, Γ)`-switching is switching-distinguishing,
`qGammaMateCount Q Γ n ≥ (1 / |Aut_Q(Γ)|) * |𝒱_Q|^(n - m) * g_{n - m} * (1 - ε_n)`
with `ε_n → 0`. -/
theorem qGammaMateCount_lowerBound_of_isSwitchingDistinguishing {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : IsQSwitchingMatrix Q)
    {Γ : SimpleGraph (Fin m)} [DecidableRel Γ.Adj] (hΓ : Γ ∈ switchingGraphs Q)
    (hswdist : SimpleGraph.IsSwitchingDistinguishing Q Γ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n : ℕ,
      (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) * (1 - ε n) ≤
      (qGammaMateCount Q Γ n : ℝ) := by
  classical
  have hcard_bound : ∀ n, m ≤ n →
      Nat.card (calSPrime Q Γ n) ≤ qGammaMateCount Q Γ n * Nat.card (Γ.autQ Q) := by
    intro n hm
    let U := {q : SimpleGraph.UnlabeledGraph n //
      ∃ G ∈ calSPrime Q Γ n, Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G = q}
    have hU_le : Nat.card U ≤ qGammaMateCount Q Γ n := by
      rw [qGammaMateCount_def, SimpleGraph.unlabeledCount_def]
      refine Nat.card_le_card_of_injective (fun q : U ↦ ⟨q.1, ?_⟩)
        (fun _ _ h ↦ Subtype.ext (by dsimp only at h; exact Subtype.mk.inj h))
      obtain ⟨G, hG, hGq⟩ := q.2
      rw [← hGq, SimpleGraph.liftUnlabeled_mk (fun e ↦ HasCospectralMateViaQGamma.iso_iff e Q Γ)]
      exact hasCospectralMateViaQGamma_of_mem_calSPrime hm hQ hswdist hG
    let π : calSPrime Q Γ n → U :=
      fun G ↦ ⟨Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G.1, G.1, G.2, rfl⟩
    have hfib_le : ∀ q : U, Nat.card {G : calSPrime Q Γ n // π G = q} ≤ Nat.card (Γ.autQ Q) := by
      intro q
      let rep : calSPrime Q Γ n := ⟨q.2.choose, q.2.choose_spec.1⟩
      have hrep_eq : Quotient.mk (SimpleGraph.isoSetoid (Fin n)) rep.1 = q.1 :=
        q.2.choose_spec.2
      let f : {G : calSPrime Q Γ n // π G = q} → {H : calSPrime Q Γ n // Nonempty (rep.1 ≃g H.1)} :=
        fun G ↦ ⟨G.1, by
          have hq : Quotient.mk (SimpleGraph.isoSetoid (Fin n)) rep.1 =
              Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G.1.1 :=
            hrep_eq.trans (congrArg Subtype.val G.2).symm
          exact Quotient.exact hq⟩
      have hf_inj : Function.Injective f := fun G₁ G₂ hEq ↦
        Subtype.ext (by dsimp only [f] at hEq; exact Subtype.mk.inj hEq)
      exact (Nat.card_le_card_of_injective f hf_inj).trans (card_isoClass_calSPrime_le rep)
    have hsigma :
        Nat.card (calSPrime Q Γ n) = ∑ q : U, Nat.card {G : calSPrime Q Γ n // π G = q} := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
    calc Nat.card (calSPrime Q Γ n)
        = ∑ q : U, Nat.card {G : calSPrime Q Γ n // π G = q} := hsigma
      _ ≤ ∑ _q : U, Nat.card (Γ.autQ Q) := Finset.sum_le_sum fun q _ ↦ hfib_le q
      _ = Nat.card U * Nat.card (Γ.autQ Q) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card]
      _ ≤ qGammaMateCount Q Γ n * Nat.card (Γ.autQ Q) :=
          Nat.mul_le_mul_right _ hU_le
  let base : ℕ → ℝ := fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
    (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
  have hbase_pos : ∀ n, 0 < base n := fun n ↦ by
    have h1 : (0 : ℝ) < Nat.card Q.respectingVecs :=
      Nat.cast_pos.mpr (card_respectingVecs_pos Q)
    have h2 : (0 : ℝ) < SimpleGraph.unlabeledGraphCount (n - m) :=
      Nat.cast_pos.mpr (SimpleGraph.unlabeledGraphCount_pos _)
    exact mul_pos (pow_pos h1 _) h2
  have : Finite (Γ ≃g Γ) := Finite.of_injective _ RelIso.toEquiv_injective
  have haut_pos : (0 : ℝ) < Nat.card (Γ.autQ Q) := Nat.cast_pos.mpr Nat.card_pos
  let v : ℕ → ℝ := fun n ↦ (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
    (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
    (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
  have hv_eq : ∀ n, v n = (1 / (Nat.card (Γ.autQ Q) : ℝ)) * base n := fun n ↦ by
    dsimp [v, base]; ring
  have hv_pos : ∀ n, 0 < v n := fun n ↦ by
    rw [hv_eq n]; exact mul_pos (by positivity) (hbase_pos n)
  have hS'_asym := isEquivalent_card_calSPrime_base hQ hΓ
  have hS'_tendsto : Tendsto (fun n ↦ (Nat.card (calSPrime Q Γ n) : ℝ) / base n) atTop (nhds 1) :=
    (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n ↦ (hbase_pos n).ne')).mp hS'_asym
  have hsub_tendsto : Tendsto (fun n ↦ max (0 : ℝ) (1 - (Nat.card (calSPrime Q Γ n) : ℝ) / base n))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun n ↦ 1 - (Nat.card (calSPrime Q Γ n) : ℝ) / base n) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hS'_tendsto
    simpa [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max h0
  have ho : (fun n ↦ max 0 (1 - (qGammaMateCount Q Γ n : ℝ) / v n)) =o[atTop] fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [(tendsto_order.mp hsub_tendsto).2 c hc, eventually_ge_atTop m] with n hn hm
    have hle_nat := hcard_bound n hm
    have hle_real : (Nat.card (calSPrime Q Γ n) : ℝ) ≤
        (qGammaMateCount Q Γ n : ℝ) * (Nat.card (Γ.autQ Q) : ℝ) := by
      exact_mod_cast hle_nat
    have hdiv_le : (Nat.card (calSPrime Q Γ n) : ℝ) / base n ≤
        (qGammaMateCount Q Γ n : ℝ) / v n := by
      rw [hv_eq n]
      have h1 : (Nat.card (calSPrime Q Γ n) : ℝ) / base n ≤
          ((qGammaMateCount Q Γ n : ℝ) * (Nat.card (Γ.autQ Q) : ℝ)) / base n :=
        div_le_div_of_nonneg_right hle_real (hbase_pos n).le
      have h2 : ((qGammaMateCount Q Γ n : ℝ) * (Nat.card (Γ.autQ Q) : ℝ)) / base n =
          (qGammaMateCount Q Γ n : ℝ) / ((1 / (Nat.card (Γ.autQ Q) : ℝ)) * base n) := by
        field_simp [haut_pos.ne', (hbase_pos n).ne']
      exact h1.trans_eq h2
    have hmax_le : max (0 : ℝ) (1 - (qGammaMateCount Q Γ n : ℝ) / v n) ≤
        max (0 : ℝ) (1 - (Nat.card (calSPrime Q Γ n) : ℝ) / base n) :=
      max_le_max_left 0 (sub_le_sub_left hdiv_le 1)
    rw [Real.norm_of_nonneg (le_max_left _ _), norm_one, mul_one]
    exact hmax_le.trans hn.le
  exact exists_one_sub_eps_le_of_eventually_ge hv_pos ho

/-- **Lemma 15 (`\label{lem:lowerbound}`)**: for a `Q`-switching matrix `Q` and `Γ ∈ ℬ_Q`, either
`qGammaMateCount Q Γ n = 0` for all `n`, or
`qGammaMateCount Q Γ n ≥ (1 / |Aut_Q(Γ)|) * |𝒱_Q|^(n - m) * g_{n - m} * (1 - ε_n)`
with `ε_n → 0`. -/
theorem qGammaMateCount_lowerBound {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q) {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    (∀ n : ℕ, qGammaMateCount Q Γ n = 0) ∨
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n : ℕ,
        (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
          (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
          (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) * (1 - ε n) ≤
        (qGammaMateCount Q Γ n : ℝ) := by
  by_cases hprod : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ
  · right
    let dΓ : DecidableRel Γ.Adj := Classical.decRel Γ.Adj
    have hswdist := (@exists_mate_iff_isSwitchingDistinguishing m Q hQ Γ dΓ hΓ).mp hprod
    exact @qGammaMateCount_lowerBound_of_isSwitchingDistinguishing m Q hQ Γ dΓ hΓ hswdist
  · left
    intro n
    rw [qGammaMateCount_def, SimpleGraph.unlabeledCount_def]
    have hemp : IsEmpty {q : SimpleGraph.UnlabeledGraph n //
        SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) q} := by
      refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
      obtain ⟨G, _, hG⟩ := hq
      exact hprod ⟨n, G, hG⟩
    exact Nat.card_of_isEmpty

/-! ### 5. Theorem 2 (`thm:generalasymp`): General Asymptotic Formula -/

/-- **Theorem 2 (`\label{thm:generalasymp}`, switching-distinguishing form)**: if `(Q, Γ)`-switching
is distinguishing and switching-distinguishing, then
`qGammaMateCount Q Γ n ~ (1 / |Aut_Q(Γ)|) * |𝒱_Q|^(n - m) * g_{n - m}` as `n → ∞`. -/
theorem qGammaMateCount_asymptotic_of_isSwitchingDistinguishing {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : IsQSwitchingMatrix Q)
    {Γ : SimpleGraph (Fin m)} [DecidableRel Γ.Adj] (hΓ : Γ ∈ switchingGraphs Q)
    (hdist : SimpleGraph.IsDistinguishing Q Γ)
    (hswdist : SimpleGraph.IsSwitchingDistinguishing Q Γ) :
    (fun n ↦ (qGammaMateCount Q Γ n : ℝ)) ~[atTop]
      fun n ↦ (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
  let v : ℕ → ℝ := fun n ↦ (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
    (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
    (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
  have : Finite (Γ ≃g Γ) := Finite.of_injective _ RelIso.toEquiv_injective
  have haut_pos : (0 : ℝ) < Nat.card (Γ.autQ Q) := Nat.cast_pos.mpr Nat.card_pos
  have hv_pos : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [base_asymp_pos Q] with n hbn
    dsimp [v]
    rw [mul_assoc]
    exact mul_pos (by positivity) hbn
  obtain ⟨ε₁, hε₁_lim, hε₁_le⟩ :=
    qGammaMateCount_lowerBound_of_isSwitchingDistinguishing hQ hΓ hswdist
  obtain ⟨ε₂, hε₂_lim, hε₂_le⟩ := qGammaMateCount_upperBound hΓ hdist
  have hl_asym : (fun n ↦ v n * (1 - ε₁ n)) ~[atTop] v := by
    refine isEquivalent_of_tendsto_one ?_
    have h1 : Tendsto (fun n ↦ 1 - ε₁ n) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε₁_lim
    refine h1.congr' ?_
    filter_upwards [hv_pos] with n hvn
    rw [Pi.div_apply]
    field_simp [hvn.ne']
  have hu_asym : (fun n ↦ v n * (1 + ε₂ n)) ~[atTop] v := by
    refine isEquivalent_of_tendsto_one ?_
    have h1 : Tendsto (fun n ↦ 1 + ε₂ n) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hε₂_lim
    refine h1.congr' ?_
    filter_upwards [hv_pos] with n hvn
    rw [Pi.div_apply]
    field_simp [hvn.ne']
  exact isEquivalent_of_bounds hv_pos hl_asym hu_asym
    (Eventually.of_forall hε₁_le) (Eventually.of_forall hε₂_le)

/-- **Theorem 2 (`\label{thm:generalasymp}`)**: if `(Q, Γ)`-switching is distinguishing and
produces at least one cospectral mate, then
`qGammaMateCount Q Γ n ~ (1 / |Aut_Q(Γ)|) * |𝒱_Q|^(n - m) * g_{n - m}` as `n → ∞`. -/
theorem qGammaMateCount_asymptotic {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q) {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q)
    (hdist : SimpleGraph.IsDistinguishing Q Γ)
    (hprod : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ) :
    (fun n ↦ (qGammaMateCount Q Γ n : ℝ)) ~[atTop]
      fun n ↦ (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
  let dΓ : DecidableRel Γ.Adj := Classical.decRel Γ.Adj
  exact @qGammaMateCount_asymptotic_of_isSwitchingDistinguishing m Q hQ Γ dΓ hΓ hdist
    ((@exists_mate_iff_isSwitchingDistinguishing m Q hQ Γ dΓ hΓ).mp hprod)

end Papers.arxiv_2503_08627
