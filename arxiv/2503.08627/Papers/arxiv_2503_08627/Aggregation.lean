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

public import Papers.arxiv_2503_08627.AsymptoticLowerBound

/-!
# Section 4.1 Aggregation of Asymptotic Bounds Across Switching Methods

This module formalizes Section 4.1 (`sec:addbounds`) of Abiad, van de Berg, and Simoens,
*Counting cospectral graphs obtained via switching* (`arXiv:2503.08627`):

1. **`stab_Q`-equivalence (`AreStabQEquivalent`)**: two switching graphs
   `Γ₁, Γ₂ : SimpleGraph (Fin m)` are equivalent under `Q.respectingVecsStab` when
   `Γ₂ = Γ₁.map σ.toEmbedding` for some `σ ∈ Q.respectingVecsStab`. If
   `¬ AreStabQEquivalent Q Γ₁ Γ₂`, no graph in `𝒮_n(Q, Γ₁)` can admit a `(Q, Γ₂)`-switching
   tuple on `[m]` (Remark after Lemma 16).
2. **Lemma 16 (`lem:combine`)**: pairwise overlap decay `o(|𝒱_Q|^(n - m) * g_{n - m})` and
   additive asymptotic count for `(Q, Γ₁)`- and `(Q, Γ₂)`-switching whenever
   `¬ AreStabQEquivalent Q Γ₁ Γ₂` (and in particular whenever `Γ₁` and `Γ₂` are non-isomorphic,
   `qMethodMateCount_pair_asymptotic` and `qMethodMateCount_pair_asymptotic_of_nonIso`).
3. **Finite-list and Orbit–Stabilizer aggregation**: induction over any finite list of pairwise
   `stab_Q`-inequivalent switching graphs (`qMethodMateCount_asymptotic_of_pairwise_not_stabQEquiv`)
   and Orbit–Stabilizer aggregation over `Q.respectingVecsStab`-invariant families
   (`qMethodMateCount_asymptotic_of_stabQ_invariant`, `qMateCount_asymptotic`).

## Main declarations

- `Papers.«arxiv-2503.08627».AreStabQEquivalent`
- `Papers.«arxiv-2503.08627».qGammaOverlapCount`
- `Papers.«arxiv-2503.08627».card_inter_calS_of_not_stabQEquiv_le`
- `Papers.«arxiv-2503.08627».isLittleO_qGammaOverlapCount`
- `Papers.«arxiv-2503.08627».qMethodMateCount_pair_asymptotic`
- `Papers.«arxiv-2503.08627».qMethodMateCount_pair_asymptotic_of_nonIso`
- `Papers.«arxiv-2503.08627».qMethodMateCount_asymptotic_of_pairwise_not_stabQEquiv`
- `Papers.«arxiv-2503.08627».qMethodMateCount_asymptotic_of_stabQ_invariant`
- `Papers.«arxiv-2503.08627».qMateCount_asymptotic`

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`),
Section 4.1 (`sec:addbounds`, lines 621–646): `\label{lem:combine}` and the remarks on
`stab_Q`-equivalence and finite aggregation.
-/

public section

namespace Papers.arxiv_2503_08627

open Filter Asymptotics
open scoped Topology Finset Matrix

/-! ### 1. `stab_Q`-Equivalence and Tuple-Set Rigidity -/

/-- Two graphs `Γ₁, Γ₂ : SimpleGraph (Fin m)` are **`stab_Q`-equivalent** if there is a vertex
permutation `σ ∈ Q.respectingVecsStab` fixing `Q.respectingVecs` setwise such that
`Γ₂ = Γ₁.map σ.toEmbedding`. -/
def AreStabQEquivalent {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ₁ Γ₂ : SimpleGraph (Fin m)) : Prop :=
  ∃ σ ∈ SimpleGraph.respectingVecsStab Q, Γ₂ = Γ₁.map σ.toEmbedding

/-- Definitional unfolding lemma for `AreStabQEquivalent`. -/
theorem areStabQEquivalent_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ₁ Γ₂ : SimpleGraph (Fin m)) :
    AreStabQEquivalent Q Γ₁ Γ₂ =
      ∃ σ ∈ SimpleGraph.respectingVecsStab Q, Γ₂ = Γ₁.map σ.toEmbedding := by rfl

@[simp, grind =]
theorem areStabQEquivalent_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ₁ Γ₂ : SimpleGraph (Fin m)) :
    AreStabQEquivalent Q Γ₁ Γ₂ ↔
      ∃ σ ∈ SimpleGraph.respectingVecsStab Q, Γ₂ = Γ₁.map σ.toEmbedding := by rfl

/-- Reflexivity of `AreStabQEquivalent`. -/
theorem AreStabQEquivalent.refl {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ : SimpleGraph (Fin m)) : AreStabQEquivalent Q Γ Γ :=
  ⟨1, Subgroup.one_mem _, by ext i j; simp⟩

/-- Symmetry of `AreStabQEquivalent`. -/
theorem AreStabQEquivalent.symm {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ₁ Γ₂ : SimpleGraph (Fin m)} (h : AreStabQEquivalent Q Γ₁ Γ₂) :
    AreStabQEquivalent Q Γ₂ Γ₁ := by
  obtain ⟨σ, hσ, rfl⟩ := h
  refine ⟨σ⁻¹, Subgroup.inv_mem _ hσ, ?_⟩
  ext i j
  simp

private lemma map_perm_adj_iff {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) (u v : V) :
    (G.map σ.toEmbedding).Adj u v ↔ G.Adj (σ⁻¹ u) (σ⁻¹ v) := by
  rw [SimpleGraph.map_adj]
  exact ⟨by rintro ⟨u', v', h, rfl, rfl⟩; simpa [Equiv.Perm.inv_def] using h,
    fun h ↦ ⟨σ⁻¹ u, σ⁻¹ v, h, σ.apply_symm_apply u, σ.apply_symm_apply v⟩⟩

/-- Transitivity of `AreStabQEquivalent`. -/
theorem AreStabQEquivalent.trans {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ₁ Γ₂ Γ₃ : SimpleGraph (Fin m)} (h₁ : AreStabQEquivalent Q Γ₁ Γ₂)
    (h₂ : AreStabQEquivalent Q Γ₂ Γ₃) : AreStabQEquivalent Q Γ₁ Γ₃ := by
  obtain ⟨σ₁, hσ₁, rfl⟩ := h₁
  obtain ⟨σ₂, hσ₂, rfl⟩ := h₂
  refine ⟨σ₂ * σ₁, Subgroup.mul_mem _ hσ₂ hσ₁, ?_⟩
  ext i j
  simp

/-- `AreStabQEquivalent Q` is an equivalence relation on `SimpleGraph (Fin m)`. -/
theorem AreStabQEquivalent.equivalence {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) :
    Equivalence (AreStabQEquivalent Q) where
  refl := AreStabQEquivalent.refl Q
  symm := AreStabQEquivalent.symm
  trans := AreStabQEquivalent.trans

/-- Non-isomorphic graphs cannot be `stab_Q`-equivalent. -/
theorem AreStabQEquivalent.not_of_isEmpty_iso {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    {Γ₁ Γ₂ : SimpleGraph (Fin m)} (hnoniso : IsEmpty (Γ₁ ≃g Γ₂)) :
    ¬ AreStabQEquivalent Q Γ₁ Γ₂ := by
  rintro ⟨σ, _, rfl⟩
  exact hnoniso.false (SimpleGraph.Iso.map σ Γ₁)

/-- `stab_Q`-equivalent graphs have `Q`-automorphism groups of equal cardinality. -/
theorem AreStabQEquivalent.card_autQ_eq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ₁ Γ₂ : SimpleGraph (Fin m)} (h : AreStabQEquivalent Q Γ₁ Γ₂) :
    Nat.card (Γ₁.autQ Q) = Nat.card (Γ₂.autQ Q) := by
  obtain ⟨σ, hσ, rfl⟩ := h
  have hσ_map : Set.MapsTo (SimpleGraph.permVecAct σ) Q.respectingVecs Q.respectingVecs :=
    (SimpleGraph.mem_respectingVecsStab_iff Q σ).mp hσ
  have hσinv_map : Set.MapsTo (SimpleGraph.permVecAct σ⁻¹) Q.respectingVecs Q.respectingVecs :=
    (SimpleGraph.mem_respectingVecsStab_iff Q σ⁻¹).mp (Subgroup.inv_mem _ hσ)
  let e : Γ₁ ≃g Γ₁.map σ.toEmbedding := SimpleGraph.Iso.map σ Γ₁
  let conjIso : (Γ₁ ≃g Γ₁) ≃ (Γ₁.map σ.toEmbedding ≃g Γ₁.map σ.toEmbedding) :=
    { toFun := fun φ ↦ e.symm.trans (φ.trans e)
      invFun := fun ψ ↦ e.trans (ψ.trans e.symm)
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }
  have hconj_eq : ∀ φ : Γ₁ ≃g Γ₁,
      (conjIso φ).toEquiv = σ * φ.toEquiv * σ⁻¹ := fun φ ↦ by
    ext x
    rfl
  let conjAut : Γ₁.autQ Q ≃ (Γ₁.map σ.toEmbedding).autQ Q :=
    { toFun := fun φ ↦ ⟨conjIso φ.1, by
        rw [SimpleGraph.mem_autQ_iff_mapsTo, hconj_eq]
        intro v hv
        rw [SimpleGraph.permVecAct_mul, SimpleGraph.permVecAct_mul]
        exact hσ_map ((SimpleGraph.mem_autQ_iff_mapsTo Q Γ₁ φ.1).mp φ.2 (hσinv_map hv))⟩
      invFun := fun ψ ↦ ⟨conjIso.symm ψ.1, by
        rw [SimpleGraph.mem_autQ_iff_mapsTo]
        intro v hv
        have hψ := (SimpleGraph.mem_autQ_iff_mapsTo Q (Γ₁.map σ.toEmbedding) ψ.1).mp ψ.2
        have h_eq : (conjIso.symm ψ.1).toEquiv = σ⁻¹ * ψ.1.toEquiv * σ := by
          ext x; rfl
        rw [h_eq, SimpleGraph.permVecAct_mul, SimpleGraph.permVecAct_mul]
        exact hσinv_map (hψ (hσ_map hv))⟩
      left_inv := fun φ ↦ Subtype.ext (conjIso.left_inv φ.1)
      right_inv := fun ψ ↦ Subtype.ext (conjIso.right_inv ψ.1) }
  exact Nat.card_congr conjAut

/-- If `G ∈ calS Q Γ₁ n` admits a `(Q, Γ₂)`-switching tuple `Y` with the same vertex range as
`firstEmb hm`, then `Γ₁` and `Γ₂` are `stab_Q`-equivalent (Remark after Lemma 16). -/
theorem areStabQEquivalent_of_eq_range_tuple {m n : ℕ} (hm : m ≤ n)
    {Q : Matrix (Fin m) (Fin m) ℝ} {Γ₁ Γ₂ : SimpleGraph (Fin m)}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hGS : G ∈ calS Q Γ₁ n) {Y : Fin m ↪ Fin n}
    (hGY : G.HasQGammaSwitchingTuple Q Γ₂ Y)
    (hrange : Set.range Y = Set.range (firstEmb hm)) :
    AreStabQEquivalent Q Γ₁ Γ₂ := by
  classical
  obtain ⟨hGT, hG_rest⟩ := (mem_calS_iff Q Γ₁ G).mp hGS
  obtain ⟨h', hGX₁, _⟩ := (mem_calT_iff Q Γ₁ G).mp hGT
  rw [Subsingleton.elim h' hm] at hGX₁
  have hGX₁_com : G.comap (firstEmb hm) = Γ₁ :=
    (SimpleGraph.hasQGammaSwitchingTuple_iff.mp hGX₁).1
  obtain ⟨hGY_com, _, hGY_out⟩ := SimpleGraph.hasQGammaSwitchingTuple_iff.mp hGY
  have hY_mem : ∀ i : Fin m, Y i ∈ Set.range (firstEmb hm) := fun i ↦
    hrange ▸ ⟨i, rfl⟩
  let f : Fin m → Set.range (firstEmb hm) := fun i ↦ ⟨Y i, hY_mem i⟩
  have hfinj : Function.Injective f := fun i₁ i₂ hEq ↦
    Y.injective (Subtype.mk.inj hEq)
  have hfsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, (Fintype.card_range (firstEmb hm)).symm⟩).2
  let toF : Fin m → Fin m := fun i ↦ (hY_mem i).choose
  have htoF : ∀ i, firstEmb hm (toF i) = Y i := fun i ↦ (hY_mem i).choose_spec
  let invF : Fin m → Fin m := fun i ↦ (hfsurj ⟨firstEmb hm i, ⟨i, rfl⟩⟩).choose
  have hinvF : ∀ i, Y (invF i) = firstEmb hm i := fun i ↦
    Subtype.mk.inj (hfsurj ⟨firstEmb hm i, ⟨i, rfl⟩⟩).choose_spec
  let σ : Equiv.Perm (Fin m) :=
    { toFun := toF
      invFun := invF
      left_inv := fun i ↦ Y.injective (by rw [hinvF (toF i), htoF i])
      right_inv := fun i ↦ (firstEmb hm).injective (by rw [htoF (invF i), hinvF i]) }
  have hσ_eq : ∀ i : Fin m, firstEmb hm (σ i) = Y i := htoF
  have hΓ₂_eq : Γ₂ = Γ₁.map σ⁻¹.toEmbedding := by
    ext i j
    rw [← hGY_com, SimpleGraph.comap_adj, ← hσ_eq i, ← hσ_eq j]
    have h1 : G.Adj (firstEmb hm (σ i)) (firstEmb hm (σ j)) ↔ Γ₁.Adj (σ i) (σ j) := by
      change (G.comap (firstEmb hm)).Adj (σ i) (σ j) ↔ Γ₁.Adj (σ i) (σ j)
      rw [hGX₁_com]
    rw [h1, map_perm_adj_iff, inv_inv]
  have hσinv_stab : σ⁻¹ ∈ SimpleGraph.respectingVecsStab Q := by
    rw [SimpleGraph.mem_respectingVecsStab_iff]
    intro v hv
    obtain ⟨y, hy⟩ := (hG_rest hm).2 v hv
    have hy_not : restEmb hm y ∉ Set.range Y := by
      rw [hrange]
      exact Set.disjoint_right.mp (disjoint_range_firstEmb_restEmb hm) ⟨y, rfl⟩
    have hvec_eq : SimpleGraph.permVecAct σ⁻¹ v =
        fun i ↦ if G.Adj (Y i) (restEmb hm y) then (1 : ℝ) else 0 := by
      ext i
      rw [SimpleGraph.permVecAct_apply, inv_inv, ← hy, outsideVec_apply, hσ_eq i]
    rw [hvec_eq]
    exact hGY_out (restEmb hm y) hy_not
  exact ⟨σ⁻¹, hσinv_stab, hΓ₂_eq⟩

/-! ### 2. Pairwise Overlap Decay and Lemma 16 (`lem:combine`) -/

/-- Number of unlabeled graphs on `n` vertices that have a cospectral mate via `(Q, Γ₁)`-switching
and also have a cospectral mate via `(Q, Γ₂)`-switching. -/
noncomputable def qGammaOverlapCount {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ₁ Γ₂ : SimpleGraph (Fin m)) (n : ℕ) : ℕ :=
  SimpleGraph.unlabeledCount
    (fun C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ₁) C ∧
      SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ₂) C) n

/-- Definitional unfolding lemma for `qGammaOverlapCount`. -/
theorem qGammaOverlapCount_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ₁ Γ₂ : SimpleGraph (Fin m)) (n : ℕ) :
    qGammaOverlapCount Q Γ₁ Γ₂ n =
      SimpleGraph.unlabeledCount
        (fun C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ₁) C ∧
          SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ₂) C) n := by rfl

/-- Symmetry of `qGammaOverlapCount` in `Γ₁` and `Γ₂`. -/
theorem qGammaOverlapCount_comm {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ₁ Γ₂ : SimpleGraph (Fin m)) (n : ℕ) :
    qGammaOverlapCount Q Γ₁ Γ₂ n = qGammaOverlapCount Q Γ₂ Γ₁ n :=
  SimpleGraph.unlabeledCount_congr fun _ ↦ and_comm

/-- When `¬ AreStabQEquivalent Q Γ₁ Γ₂` and `m < n`, at most `m * n ^ (m - 1) * |𝒯_{n-1}(Q, Γ₁)|`
graphs in `calS Q Γ₁ n` admit a `(Q, Γ₂)`-switching tuple. -/
theorem card_inter_calS_of_not_stabQEquiv_le {m n : ℕ} (hm : m < n)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : IsQSwitchingMatrix Q)
    {Γ₁ Γ₂ : SimpleGraph (Fin m)} (hne : ¬ AreStabQEquivalent Q Γ₁ Γ₂) :
    Nat.card {G : calS Q Γ₁ n // ∃ Y : Fin m ↪ Fin n,
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
        Q Γ₂ Y} ≤
      m * n ^ (m - 1) * Nat.card (calT Q Γ₁ (n - 1)) := by
  classical
  let f : {G : calS Q Γ₁ n // ∃ Y : Fin m ↪ Fin n,
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
        Q Γ₂ Y} →
    {G : calS Q Γ₁ n // ∃ Y : Fin m ↪ Fin n,
      Set.range Y ≠ Set.range (firstEmb hm.le) ∧
      @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
        Q Γ₂ Y} := fun x ↦
    ⟨x.1, x.2.choose, fun hrange ↦
      hne (areStabQEquivalent_of_eq_range_tuple hm.le x.1.2 x.2.choose_spec hrange),
      x.2.choose_spec⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ hEq ↦
    Subtype.ext (by dsimp only [f] at hEq; exact Subtype.mk.inj hEq)
  exact (Nat.card_le_card_of_injective f hf_inj).trans
    (card_calS_exists_other_tuple_le hm hQ hQ Γ₁ Γ₂)

/-- Every unlabeled graph counted in `qGammaOverlapCount Q Γ₁ Γ₂ n` has a representative in
`calT Q Γ₁ n` admitting a `(Q, Γ₂)`-switching tuple, yielding a natural-number upper bound. -/
theorem qGammaOverlapCount_le_card_sdiff_add_tuple {m n : ℕ}
    (Q : Matrix (Fin m) (Fin m) ℝ) (Γ₁ Γ₂ : SimpleGraph (Fin m)) :
    qGammaOverlapCount Q Γ₁ Γ₂ n ≤
      (Nat.card (calT Q Γ₁ n) - Nat.card (calS Q Γ₁ n)) +
        Nat.card {G : calS Q Γ₁ n // ∃ Y : Fin m ↪ Fin n,
          @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
            Q Γ₂ Y} := by
  classical
  let U := {C : SimpleGraph.UnlabeledGraph n //
    SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ₁) C ∧
    SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ₂) C}
  have hex_rep : ∀ u : U, ∃ G : SimpleGraph (Fin n),
      Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G = u.1 ∧
      G ∈ calT Q Γ₁ n ∧
      ∃ Y : Fin m ↪ Fin n,
        @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G (Classical.decRel G.Adj)
          Q Γ₂ Y := by
    intro u
    obtain ⟨G₁, hG₁_q, hG₁_mate⟩ := u.2.1
    rw [hasCospectralMateViaQGamma_iff] at hG₁_mate
    obtain ⟨X₁, hGX₁, _⟩ := hG₁_mate
    obtain ⟨G, hGT, ⟨e₁⟩⟩ := exists_iso_calT_of_hasQGammaSwitchingTuple hGX₁
    have hG_q : Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G = u.1 := by
      rw [← hG₁_q]
      exact Quotient.sound ⟨e₁.symm⟩
    obtain ⟨G₂, hG₂_q, hG₂_mate⟩ := u.2.2
    have hiso₂ : Nonempty (G₂ ≃g G) := Quotient.exact (hG₂_q.trans hG_q.symm)
    obtain ⟨e₂⟩ := hiso₂
    have hG_mate₂ : HasCospectralMateViaQGamma G Q Γ₂ :=
      (HasCospectralMateViaQGamma.iso_iff e₂ Q Γ₂).mp hG₂_mate
    rw [hasCospectralMateViaQGamma_iff] at hG_mate₂
    obtain ⟨Y, hGY, _⟩ := hG_mate₂
    exact ⟨G, hG_q, hGT, Y, hGY⟩
  let Bad := {G : calS Q Γ₁ n // ∃ Y : Fin m ↪ Fin n,
    @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G.1 (Classical.decRel G.1.Adj)
      Q Γ₂ Y}
  let f : U → ↑(calT Q Γ₁ n \ calS Q Γ₁ n) ⊕ Bad := fun u ↦
    let G := (hex_rep u).choose
    let hspec := (hex_rep u).choose_spec
    if hS : G ∈ calS Q Γ₁ n then
      Sum.inr ⟨⟨G, hS⟩, hspec.2.2⟩
    else
      Sum.inl ⟨G, hspec.2.1, hS⟩
  have hf_inj : Function.Injective f := fun u₁ u₂ hEq ↦ by
    have hG_eq : (hex_rep u₁).choose = (hex_rep u₂).choose := by
      dsimp only [f] at hEq
      split_ifs at hEq with h1 h2
      · exact Subtype.mk.inj (Subtype.mk.inj (Sum.inr.inj hEq))
      · exact Subtype.mk.inj (Sum.inl.inj hEq)
    have hq₁ := (hex_rep u₁).choose_spec.1
    have hq₂ := (hex_rep u₂).choose_spec.1
    exact Subtype.ext (hq₁.symm.trans ((congrArg _ hG_eq).trans hq₂))
  let Tfin := Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ calT Q Γ₁ n)
  let Sfin := Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ calS Q Γ₁ n)
  have hST : Sfin ⊆ Tfin := fun G hG ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      calS_subset_calT Q Γ₁ n (Finset.mem_filter.mp hG).2⟩
  have hsdiff_eq : Nat.card ↑(calT Q Γ₁ n \ calS Q Γ₁ n) =
      Nat.card (calT Q Γ₁ n) - Nat.card (calS Q Γ₁ n) := by
    have h1 : Nat.card ↑(calT Q Γ₁ n \ calS Q Γ₁ n) = #(Tfin \ Sfin) := by
      rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
      congr 1; ext G; simp [Tfin, Sfin]
    have h2 : Nat.card (calT Q Γ₁ n) = #Tfin := by
      rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
    have h3 : Nat.card (calS Q Γ₁ n) = #Sfin := by
      rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
    rw [h1, h2, h3, Finset.card_sdiff_of_subset hST]
  rw [qGammaOverlapCount_def, SimpleGraph.unlabeledCount_def]
  calc Nat.card U
      ≤ Nat.card (↑(calT Q Γ₁ n \ calS Q Γ₁ n) ⊕ Bad) :=
        Nat.card_le_card_of_injective f hf_inj
    _ = Nat.card ↑(calT Q Γ₁ n \ calS Q Γ₁ n) + Nat.card Bad := Nat.card_sum
    _ = (Nat.card (calT Q Γ₁ n) - Nat.card (calS Q Γ₁ n)) + Nat.card Bad := by
        rw [hsdiff_eq]

/-- When `¬ AreStabQEquivalent Q Γ₁ Γ₂`, the number of unlabeled graphs on `n` vertices that
have cospectral mates via both `(Q, Γ₁)`-switching and `(Q, Γ₂)`-switching is
`o(|𝒱_Q|^(n - m) * g_{n - m})`. -/
theorem isLittleO_qGammaOverlapCount {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q) {Γ₁ Γ₂ : SimpleGraph (Fin m)}
    (hΓ₁ : Γ₁ ∈ switchingGraphs Q) (hne : ¬ AreStabQEquivalent Q Γ₁ Γ₂) :
    (fun n ↦ (qGammaOverlapCount Q Γ₁ Γ₂ n : ℝ)) =o[atTop]
      fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
  classical
  let base : ℕ → ℝ := fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
    (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
  have hT_o : ((fun n ↦ (Nat.card (calT Q Γ₁ n) : ℝ)) - base) =o[atTop] base := by
    have hev : ((fun n ↦ (Nat.card (calT Q Γ₁ n) : ℝ)) - base) =ᶠ[atTop] 0 := by
      filter_upwards [eventually_ge_atTop m] with n hm
      simp only [Pi.sub_apply, Pi.zero_apply, base]
      rw [card_calT hm hΓ₁, Nat.cast_mul, Nat.cast_pow, sub_self]
    exact (Asymptotics.isLittleO_zero base atTop).congr' hev.symm EventuallyEq.rfl
  have hS_o : ((fun n ↦ (Nat.card (calS Q Γ₁ n) : ℝ)) - base) =o[atTop] base :=
    (isEquivalent_card_calS hΓ₁).isLittleO
  have hTS_o : (fun n ↦ (Nat.card (calT Q Γ₁ n) : ℝ) - (Nat.card (calS Q Γ₁ n) : ℝ)) =o[atTop]
      base := by
    have hsub := hT_o.sub hS_o
    refine hsub.congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    simp only [Pi.sub_apply]
    ring
  have hsum_o := hTS_o.add (isLittleO_mul_pow_card_calT_pred_base hΓ₁)
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Asymptotics.isLittleO_iff.mp hsum_o hc, eventually_ge_atTop (m + 1)]
    with n hn hnm1
  have hm : m < n := by omega
  have hcard_le : Nat.card (calS Q Γ₁ n) ≤ Nat.card (calT Q Γ₁ n) :=
    Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, calS_subset_calT Q Γ₁ n x.2⟩)
      (fun _ _ h ↦ Subtype.ext (by dsimp only at h; exact Subtype.mk.inj h))
  have hnat_le := (qGammaOverlapCount_le_card_sdiff_add_tuple Q Γ₁ Γ₂).trans
    (Nat.add_le_add_left (card_inter_calS_of_not_stabQEquiv_le hm hQ hne) _)
  have hreal_le : (qGammaOverlapCount Q Γ₁ Γ₂ n : ℝ) ≤
      ((Nat.card (calT Q Γ₁ n) : ℝ) - (Nat.card (calS Q Γ₁ n) : ℝ)) +
        ((m : ℝ) * (n : ℝ) ^ (m - 1) * (Nat.card (calT Q Γ₁ (n - 1)) : ℝ)) := by
    have hcast : ((Nat.card (calT Q Γ₁ n) - Nat.card (calS Q Γ₁ n) : ℕ) : ℝ) =
        (Nat.card (calT Q Γ₁ n) : ℝ) - (Nat.card (calS Q Γ₁ n) : ℝ) :=
      Nat.cast_sub hcard_le
    have hle : (qGammaOverlapCount Q Γ₁ Γ₂ n : ℝ) ≤
        (((Nat.card (calT Q Γ₁ n) - Nat.card (calS Q Γ₁ n)) +
          m * n ^ (m - 1) * Nat.card (calT Q Γ₁ (n - 1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_le
    push_cast at hle
    rwa [hcast] at hle
  have hrhs_nn : 0 ≤ ((Nat.card (calT Q Γ₁ n) : ℝ) - (Nat.card (calS Q Γ₁ n) : ℝ)) +
      ((m : ℝ) * (n : ℝ) ^ (m - 1) * (Nat.card (calT Q Γ₁ (n - 1)) : ℝ)) := by
    have h1 : 0 ≤ (Nat.card (calT Q Γ₁ n) : ℝ) - (Nat.card (calS Q Γ₁ n) : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr hcard_le)
    have h2 : 0 ≤ (m : ℝ) * (n : ℝ) ^ (m - 1) * (Nat.card (calT Q Γ₁ (n - 1)) : ℝ) := by
      positivity
    exact add_nonneg h1 h2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [Real.norm_of_nonneg hrhs_nn] at hn
  exact hreal_le.trans hn

/-- Singleton specialization: `qMethodMateCount Q {Γ} n = qGammaMateCount Q Γ n`. -/
@[simp]
theorem qMethodMateCount_singleton {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ : SimpleGraph (Fin m)) (n : ℕ) :
    qMethodMateCount Q ({Γ} : Set (SimpleGraph (Fin m))) n = qGammaMateCount Q Γ n := by
  rw [qMethodMateCount_def, qGammaMateCount_def]
  refine SimpleGraph.unlabeledCount_congr fun C ↦
    SimpleGraph.liftUnlabeled_congr (fun G ↦ ?_) C
  rw [hasCospectralMateViaMethod_iff]
  simp

/-- Inclusion–exclusion identity for `qMethodMateCount` on a union of two sets of switching
graphs. -/
theorem qMethodMateCount_union_add_overlap {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (ℬ₁ ℬ₂ : Set (SimpleGraph (Fin m))) (n : ℕ) :
    qMethodMateCount Q (ℬ₁ ∪ ℬ₂) n +
      SimpleGraph.unlabeledCount
        (fun C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C ∧
          SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₂) C) n =
      qMethodMateCount Q ℬ₁ n + qMethodMateCount Q ℬ₂ n := by
  have hunion_lift : ∀ C : SimpleGraph.UnlabeledGraph n,
      SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q (ℬ₁ ∪ ℬ₂)) C ↔
        SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C ∨
          SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₂) C := by
    intro C
    rw [SimpleGraph.liftUnlabeled_def, SimpleGraph.liftUnlabeled_def,
      SimpleGraph.liftUnlabeled_def]
    refine ⟨fun ⟨G, hG, hM⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [hasCospectralMateViaMethod_iff] at hM
      obtain ⟨Γ, hΓ, hGΓ⟩ := hM
      rcases hΓ with h1 | h2
      · exact Or.inl ⟨G, hG, (hasCospectralMateViaMethod_iff G Q ℬ₁).mpr ⟨Γ, h1, hGΓ⟩⟩
      · exact Or.inr ⟨G, hG, (hasCospectralMateViaMethod_iff G Q ℬ₂).mpr ⟨Γ, h2, hGΓ⟩⟩
    · rcases h with ⟨G, hG, h1⟩ | ⟨G, hG, h2⟩
      · obtain ⟨Γ, hΓ, hGΓ⟩ := (hasCospectralMateViaMethod_iff G Q ℬ₁).mp h1
        exact ⟨G, hG, (hasCospectralMateViaMethod_iff G Q (ℬ₁ ∪ ℬ₂)).mpr ⟨Γ, Or.inl hΓ, hGΓ⟩⟩
      · obtain ⟨Γ, hΓ, hGΓ⟩ := (hasCospectralMateViaMethod_iff G Q ℬ₂).mp h2
        exact ⟨G, hG, (hasCospectralMateViaMethod_iff G Q (ℬ₁ ∪ ℬ₂)).mpr ⟨Γ, Or.inr hΓ, hGΓ⟩⟩
  have h1 := SimpleGraph.unlabeledCount_inter_add_sdiff
    (fun {n} C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C ∨
      SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₂) C)
    (fun {n} C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C) n
  have h2 := SimpleGraph.unlabeledCount_inter_add_sdiff
    (fun {n} C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₂) C)
    (fun {n} C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C) n
  have h1_left : SimpleGraph.unlabeledCount
      (fun C ↦ (SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C ∨
        SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₂) C) ∧
        SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C) n =
      qMethodMateCount Q ℬ₁ n := by
    rw [qMethodMateCount_def]
    exact SimpleGraph.unlabeledCount_congr fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
  have h1_right : SimpleGraph.unlabeledCount
      (fun C ↦ (SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C ∨
        SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₂) C) ∧
        ¬ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C) n =
      SimpleGraph.unlabeledCount
        (fun C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₂) C ∧
          ¬ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C) n :=
    SimpleGraph.unlabeledCount_congr fun _ ↦
      ⟨fun ⟨h, hn⟩ ↦ ⟨h.resolve_left hn, hn⟩, fun ⟨h2', hn⟩ ↦ ⟨Or.inr h2', hn⟩⟩
  have h2_left : SimpleGraph.unlabeledCount
      (fun C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₂) C ∧
        SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C) n =
      SimpleGraph.unlabeledCount
        (fun C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C ∧
          SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₂) C) n :=
    SimpleGraph.unlabeledCount_congr fun _ ↦ and_comm
  have h1_rhs : SimpleGraph.unlabeledCount
      (fun C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₁) C ∨
        SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ₂) C) n =
      qMethodMateCount Q (ℬ₁ ∪ ℬ₂) n := by
    rw [qMethodMateCount_def]
    exact SimpleGraph.unlabeledCount_congr fun C ↦ (hunion_lift C).symm
  rw [h1_left, h1_right, h1_rhs] at h1
  rw [h2_left, ← qMethodMateCount_def] at h2
  omega

/-- Pair inclusion–exclusion identity for `qMethodMateCount Q {Γ₁, Γ₂} n`. -/
theorem qMethodMateCount_pair_add_overlap {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ₁ Γ₂ : SimpleGraph (Fin m)) (n : ℕ) :
    qMethodMateCount Q ({Γ₁, Γ₂} : Set (SimpleGraph (Fin m))) n +
      qGammaOverlapCount Q Γ₁ Γ₂ n =
      qGammaMateCount Q Γ₁ n + qGammaMateCount Q Γ₂ n := by
  have hpair : ({Γ₁, Γ₂} : Set (SimpleGraph (Fin m))) = {Γ₁} ∪ {Γ₂} :=
    Set.insert_eq Γ₁ {Γ₂}
  rw [hpair]
  have h := qMethodMateCount_union_add_overlap Q {Γ₁} {Γ₂} n
  rw [qMethodMateCount_singleton, qMethodMateCount_singleton] at h
  have hover : SimpleGraph.unlabeledCount
      (fun C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q {Γ₁}) C ∧
        SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q {Γ₂}) C) n =
      qGammaOverlapCount Q Γ₁ Γ₂ n := by
    rw [qGammaOverlapCount_def]
    refine SimpleGraph.unlabeledCount_congr fun C ↦ and_congr
      (SimpleGraph.liftUnlabeled_congr (fun G ↦ ?_) C)
      (SimpleGraph.liftUnlabeled_congr (fun G ↦ ?_) C)
    · rw [hasCospectralMateViaMethod_iff]; simp
    · rw [hasCospectralMateViaMethod_iff]; simp
  rwa [hover] at h

/-- **Lemma 16 (`\label{lem:combine}`, `stab_Q`-inequivalent form)**: if `(Q, Γ₁)`-switching and
`(Q, Γ₂)`-switching are distinguishing mate-producing switching methods with
`¬ AreStabQEquivalent Q Γ₁ Γ₂`, then the number of unlabeled graphs on `n` vertices having a
cospectral mate through either `(Q, Γ₁)`-switching or `(Q, Γ₂)`-switching is asymptotically
`(1 / |Aut_Q(Γ₁)| + 1 / |Aut_Q(Γ₂)|) * |𝒱_Q|^(n - m) * g_{n - m}`. -/
theorem qMethodMateCount_pair_asymptotic {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q) {Γ₁ Γ₂ : SimpleGraph (Fin m)}
    (hΓ₁ : Γ₁ ∈ switchingGraphs Q) (hΓ₂ : Γ₂ ∈ switchingGraphs Q)
    (hdist₁ : SimpleGraph.IsDistinguishing Q Γ₁) (hdist₂ : SimpleGraph.IsDistinguishing Q Γ₂)
    (hprod₁ : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ₁)
    (hprod₂ : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ₂)
    (hne : ¬ AreStabQEquivalent Q Γ₁ Γ₂) :
    (fun n ↦ (qMethodMateCount Q ({Γ₁, Γ₂} : Set (SimpleGraph (Fin m))) n : ℝ)) ~[atTop]
      fun n ↦ (1 / (Nat.card (Γ₁.autQ Q) : ℝ) + 1 / (Nat.card (Γ₂.autQ Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
  classical
  let base : ℕ → ℝ := fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
    (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
  let c₁ : ℝ := 1 / (Nat.card (Γ₁.autQ Q) : ℝ)
  let c₂ : ℝ := 1 / (Nat.card (Γ₂.autQ Q) : ℝ)
  have : Finite (Γ₁ ≃g Γ₁) := Finite.of_injective _ RelIso.toEquiv_injective
  have : Finite (Γ₂ ≃g Γ₂) := Finite.of_injective _ RelIso.toEquiv_injective
  have hc₁_pos : 0 < c₁ := by have := Nat.card_pos (α := Γ₁.autQ Q); positivity
  have hc₂_pos : 0 < c₂ := by have := Nat.card_pos (α := Γ₂.autQ Q); positivity
  have h1_o : ((fun n ↦ (qGammaMateCount Q Γ₁ n : ℝ)) - fun n ↦ c₁ * base n) =o[atTop] base := by
    have h := (qGammaMateCount_asymptotic hQ hΓ₁ hdist₁ hprod₁).isLittleO
    have heq : (fun n ↦ (1 / (Nat.card (Γ₁.autQ Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)) = fun n ↦ c₁ * base n := by
      ext n; dsimp [c₁, base]; ring
    rw [heq] at h
    exact (Asymptotics.isLittleO_const_mul_right_iff hc₁_pos.ne').mp h
  have h2_o : ((fun n ↦ (qGammaMateCount Q Γ₂ n : ℝ)) - fun n ↦ c₂ * base n) =o[atTop] base := by
    have h := (qGammaMateCount_asymptotic hQ hΓ₂ hdist₂ hprod₂).isLittleO
    have heq : (fun n ↦ (1 / (Nat.card (Γ₂.autQ Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)) = fun n ↦ c₂ * base n := by
      ext n; dsimp [c₂, base]; ring
    rw [heq] at h
    exact (Asymptotics.isLittleO_const_mul_right_iff hc₂_pos.ne').mp h
  have hover_o := isLittleO_qGammaOverlapCount hQ hΓ₁ hne
  have hdiff_o : ((fun n ↦ (qMethodMateCount Q ({Γ₁, Γ₂} : Set (SimpleGraph (Fin m))) n : ℝ)) -
      fun n ↦ (c₁ + c₂) * base n) =o[atTop] base := by
    have hcomb := (h1_o.add h2_o).sub hover_o
    refine hcomb.congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    have hnat := qMethodMateCount_pair_add_overlap Q Γ₁ Γ₂ n
    have hreal : (qMethodMateCount Q ({Γ₁, Γ₂} : Set (SimpleGraph (Fin m))) n : ℝ) +
        (qGammaOverlapCount Q Γ₁ Γ₂ n : ℝ) =
        (qGammaMateCount Q Γ₁ n : ℝ) + (qGammaMateCount Q Γ₂ n : ℝ) := by
      exact_mod_cast hnat
    simp only [Pi.sub_apply]
    linarith
  have hc_sum_pos : 0 < c₁ + c₂ := add_pos hc₁_pos hc₂_pos
  have hres := ((Asymptotics.isLittleO_const_mul_right_iff hc_sum_pos.ne').mpr hdiff_o).isEquivalent
  have heq_rhs : (fun n ↦ (c₁ + c₂) * base n) =
      fun n ↦ (1 / (Nat.card (Γ₁.autQ Q) : ℝ) + 1 / (Nat.card (Γ₂.autQ Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
    ext n; dsimp [c₁, c₂, base]; ring
  rwa [heq_rhs] at hres

/-- **Lemma 16 (`\label{lem:combine}`)**: when `Γ₁` and `Γ₂` are non-isomorphic distinguishing
mate-producing `Q`-switching graphs, the number of unlabeled graphs on `n` vertices having a
cospectral mate through either `(Q, Γ₁)`-switching or `(Q, Γ₂)`-switching is asymptotically
`(1 / |Aut_Q(Γ₁)| + 1 / |Aut_Q(Γ₂)|) * |𝒱_Q|^(n - m) * g_{n - m}`. -/
theorem qMethodMateCount_pair_asymptotic_of_nonIso {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q) {Γ₁ Γ₂ : SimpleGraph (Fin m)}
    (hΓ₁ : Γ₁ ∈ switchingGraphs Q) (hΓ₂ : Γ₂ ∈ switchingGraphs Q)
    (hdist₁ : SimpleGraph.IsDistinguishing Q Γ₁) (hdist₂ : SimpleGraph.IsDistinguishing Q Γ₂)
    (hprod₁ : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ₁)
    (hprod₂ : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ₂)
    (hnoniso : IsEmpty (Γ₁ ≃g Γ₂)) :
    (fun n ↦ (qMethodMateCount Q ({Γ₁, Γ₂} : Set (SimpleGraph (Fin m))) n : ℝ)) ~[atTop]
      fun n ↦ (1 / (Nat.card (Γ₁.autQ Q) : ℝ) + 1 / (Nat.card (Γ₂.autQ Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) :=
  qMethodMateCount_pair_asymptotic hQ hΓ₁ hΓ₂ hdist₁ hdist₂ hprod₁ hprod₂
    (AreStabQEquivalent.not_of_isEmpty_iso Q hnoniso)

/-! ### 3. Finite-List Aggregation -/

private lemma isLittleO_sum_overlap_list {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q) {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    ∀ L : List (SimpleGraph (Fin m)),
      (∀ Γ' ∈ L, ¬ AreStabQEquivalent Q Γ Γ') →
      (fun n ↦ ((L.map fun Γ' ↦ qGammaOverlapCount Q Γ Γ' n).sum : ℝ)) =o[atTop]
        fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
          (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
  | [], _ => by
      refine (Asymptotics.isLittleO_zero _ atTop).congr' ?_ EventuallyEq.rfl
      filter_upwards with n
      simp
  | Γ' :: M, hne => by
      have h1 := isLittleO_qGammaOverlapCount hQ hΓ (hne Γ' List.mem_cons_self)
      have ih := isLittleO_sum_overlap_list hQ hΓ M
        (fun Γ'' h ↦ hne Γ'' (List.mem_cons_of_mem Γ' h))
      refine (h1.add ih).congr' ?_ EventuallyEq.rfl
      filter_upwards with n
      simp

private lemma qMethodMateCount_list_sub_isLittleO {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q) :
    ∀ L : List (SimpleGraph (Fin m)),
      (∀ Γ ∈ L, Γ ∈ switchingGraphs Q) →
      (∀ Γ ∈ L, SimpleGraph.IsDistinguishing Q Γ) →
      (∀ Γ ∈ L, ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ) →
      L.Pairwise (fun Γ₁ Γ₂ ↦ ¬ AreStabQEquivalent Q Γ₁ Γ₂) →
      ((fun n ↦ (qMethodMateCount Q {Γ | Γ ∈ L} n : ℝ)) -
        fun n ↦ (L.map fun Γ ↦ (1 : ℝ) / (Nat.card (Γ.autQ Q) : ℝ)).sum *
          ((Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
            (SimpleGraph.unlabeledGraphCount (n - m) : ℝ))) =o[atTop]
        fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
          (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
  | [], _, _, _, _ => by
      have h0 : ∀ n : ℕ, qMethodMateCount Q {Γ | Γ ∈ ([] : List (SimpleGraph (Fin m)))} n = 0 := by
        intro n
        rw [qMethodMateCount_def, SimpleGraph.unlabeledCount_def]
        have hemp : IsEmpty {C : SimpleGraph.UnlabeledGraph n //
            SimpleGraph.liftUnlabeled
              (fun G ↦ HasCospectralMateViaMethod G Q {Γ | Γ ∈ ([] : List (SimpleGraph (Fin m)))})
              C} := by
          refine ⟨fun ⟨C, hC⟩ ↦ ?_⟩
          obtain ⟨G, _, hM⟩ := hC
          obtain ⟨Γ, hΓ, _⟩ := (hasCospectralMateViaMethod_iff G Q _).mp hM
          exact List.not_mem_nil hΓ
        exact Nat.card_of_isEmpty
      refine (Asymptotics.isLittleO_zero _ atTop).congr' ?_ EventuallyEq.rfl
      filter_upwards with n
      have hcast : (qMethodMateCount Q {Γ | Γ ∈ ([] : List (SimpleGraph (Fin m)))} n : ℝ) = 0 := by
        exact_mod_cast h0 n
      change (0 : ℝ) = (qMethodMateCount Q {Γ | Γ ∈ ([] : List (SimpleGraph (Fin m)))} n : ℝ) -
        (([] : List (SimpleGraph (Fin m))).map fun Γ ↦
          (1 : ℝ) / (Nat.card (Γ.autQ Q) : ℝ)).sum *
          ((Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
            (SimpleGraph.unlabeledGraphCount (n - m) : ℝ))
      rw [hcast, List.map_nil, List.sum_nil, zero_mul, sub_zero]
  | Γ :: L', hmem, hdist, hprod, hpair => by
      classical
      rw [List.pairwise_cons] at hpair
      have hΓ_mem : Γ ∈ switchingGraphs Q := hmem Γ List.mem_cons_self
      have hΓ_dist : SimpleGraph.IsDistinguishing Q Γ := hdist Γ List.mem_cons_self
      have hΓ_prod := hprod Γ List.mem_cons_self
      have hL'_mem : ∀ Γ' ∈ L', Γ' ∈ switchingGraphs Q :=
        fun Γ' h ↦ hmem Γ' (List.mem_cons_of_mem Γ h)
      have hL'_dist : ∀ Γ' ∈ L', SimpleGraph.IsDistinguishing Q Γ' :=
        fun Γ' h ↦ hdist Γ' (List.mem_cons_of_mem Γ h)
      have hL'_prod : ∀ Γ' ∈ L', ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
          HasCospectralMateViaQGamma G Q Γ' :=
        fun Γ' h ↦ hprod Γ' (List.mem_cons_of_mem Γ h)
      have ih := qMethodMateCount_list_sub_isLittleO hQ L' hL'_mem hL'_dist hL'_prod hpair.2
      let base : ℕ → ℝ := fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
      let cΓ : ℝ := 1 / (Nat.card (Γ.autQ Q) : ℝ)
      have : Finite (Γ ≃g Γ) := Finite.of_injective _ RelIso.toEquiv_injective
      have hcΓ_pos : 0 < cΓ := by have := Nat.card_pos (α := Γ.autQ Q); positivity
      have hΓ_o : ((fun n ↦ (qGammaMateCount Q Γ n : ℝ)) - fun n ↦ cΓ * base n) =o[atTop]
          base := by
        have h := (qGammaMateCount_asymptotic hQ hΓ_mem hΓ_dist hΓ_prod).isLittleO
        have heq : (fun n ↦ (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
            (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
            (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)) = fun n ↦ cΓ * base n := by
          ext n; dsimp [cΓ, base]; ring
        rw [heq] at h
        exact (Asymptotics.isLittleO_const_mul_right_iff hcΓ_pos.ne').mp h
      let Ov : ℕ → ℕ := fun n ↦ SimpleGraph.unlabeledCount
        (fun C ↦ SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q {Γ}) C ∧
          SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q {Γ' | Γ' ∈ L'}) C) n
      have hOv_le : ∀ n : ℕ, Ov n ≤ (L'.map fun Γ' ↦ qGammaOverlapCount Q Γ Γ' n).sum := by
        intro n
        dsimp [Ov]
        rw [SimpleGraph.unlabeledCount_def]
        let S_ov := {C : SimpleGraph.UnlabeledGraph n //
          SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q {Γ}) C ∧
          SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q {Γ' | Γ' ∈ L'}) C}
        let f : S_ov → Σ i : Fin L'.length,
            {C : SimpleGraph.UnlabeledGraph n //
              SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) C ∧
              SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q L'[i]) C} :=
          fun u ↦
            have h1 : SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) u.1 := by
              obtain ⟨G, hG, hM⟩ := u.2.1
              obtain ⟨Γ₀, hΓ₀, hG₀⟩ := (hasCospectralMateViaMethod_iff G Q {Γ}).mp hM
              rw [Set.mem_singleton_iff] at hΓ₀
              subst hΓ₀
              exact ⟨G, hG, hG₀⟩
            have hex : ∃ i : Fin L'.length,
                SimpleGraph.liftUnlabeled
                  (fun G ↦ HasCospectralMateViaQGamma G Q L'[i]) u.1 := by
              obtain ⟨G, hG, hM⟩ := u.2.2
              obtain ⟨Γ', hΓ', hG'⟩ := (hasCospectralMateViaMethod_iff G Q {Γ' | Γ' ∈ L'}).mp hM
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hΓ'
              exact ⟨⟨k, hk⟩, G, hG, hG'⟩
            ⟨hex.choose, u.1, h1, hex.choose_spec⟩
        have hf_inj : Function.Injective f := fun u₁ u₂ hEq ↦ by
          have hval : (f u₁).2.1 = (f u₂).2.1 :=
            congrArg (fun z : Σ i : Fin L'.length,
              {C : SimpleGraph.UnlabeledGraph n //
                SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) C ∧
                SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q L'[i]) C} ↦
              z.2.1) hEq
          exact Subtype.ext hval
        have hsum_eq : (∑ i : Fin L'.length,
            Nat.card {C : SimpleGraph.UnlabeledGraph n //
              SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) C ∧
              SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q L'[i]) C}) =
            (L'.map fun Γ' ↦ qGammaOverlapCount Q Γ Γ' n).sum := by
          rw [← List.sum_ofFn]
          congr 1
          conv_rhs => rw [← List.ofFn_getElem (xs := L'), List.map_ofFn]
          rfl
        calc Nat.card S_ov
            ≤ Nat.card (Σ i : Fin L'.length,
                {C : SimpleGraph.UnlabeledGraph n //
                  SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) C ∧
                  SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q L'[i]) C}) :=
              Nat.card_le_card_of_injective f hf_inj
          _ = ∑ i : Fin L'.length,
                Nat.card {C : SimpleGraph.UnlabeledGraph n //
                  SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) C ∧
                  SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q L'[i]) C} :=
              Nat.card_sigma
          _ = (L'.map fun Γ' ↦ qGammaOverlapCount Q Γ Γ' n).sum := hsum_eq
      have hOv_o : (fun n ↦ (Ov n : ℝ)) =o[atTop] base := by
        have hsum_o := isLittleO_sum_overlap_list hQ hΓ_mem L' hpair.1
        refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
        filter_upwards [Asymptotics.isLittleO_iff.mp hsum_o hc] with n hn
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn ⊢
        exact (Nat.cast_le.mpr (hOv_le n)).trans hn
      have hset_eq : ({Γ' | Γ' ∈ Γ :: L'} : Set (SimpleGraph (Fin m))) =
          {Γ} ∪ {Γ' | Γ' ∈ L'} := by
        ext Γ'
        simp
      have hcomb := (hΓ_o.add ih).sub hOv_o
      refine hcomb.congr' ?_ EventuallyEq.rfl
      filter_upwards with n
      have hnat := qMethodMateCount_union_add_overlap Q {Γ} {Γ' | Γ' ∈ L'} n
      rw [← hset_eq, qMethodMateCount_singleton] at hnat
      have hreal : (qMethodMateCount Q {Γ' | Γ' ∈ Γ :: L'} n : ℝ) + (Ov n : ℝ) =
          (qGammaMateCount Q Γ n : ℝ) + (qMethodMateCount Q {Γ' | Γ' ∈ L'} n : ℝ) := by
        exact_mod_cast hnat
      simp only [Pi.sub_apply, List.map_cons, List.sum_cons]
      dsimp [cΓ, base]
      linarith

/-- **Finite-list aggregation (Section 4.1, line 638)**: for any finite list `L` of pairwise
`stab_Q`-inequivalent distinguishing mate-producing `Q`-switching graphs,
`qMethodMateCount Q {Γ | Γ ∈ L} n ~ (∑ Γ ∈ L, 1 / |Aut_Q(Γ)|) * |𝒱_Q|^(n - m) * g_{n - m}`. -/
theorem qMethodMateCount_asymptotic_of_pairwise_not_stabQEquiv {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : IsQSwitchingMatrix Q)
    (L : List (SimpleGraph (Fin m)))
    (hmem : ∀ Γ ∈ L, Γ ∈ switchingGraphs Q)
    (hdist : ∀ Γ ∈ L, SimpleGraph.IsDistinguishing Q Γ)
    (hprod : ∀ Γ ∈ L, ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ)
    (hpair : L.Pairwise (fun Γ₁ Γ₂ ↦ ¬ AreStabQEquivalent Q Γ₁ Γ₂)) :
    (fun n ↦ (qMethodMateCount Q {Γ | Γ ∈ L} n : ℝ)) ~[atTop]
      fun n ↦ (L.map fun Γ ↦ (1 : ℝ) / (Nat.card (Γ.autQ Q) : ℝ)).sum *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
  let base : ℕ → ℝ := fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
    (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
  have hsub := qMethodMateCount_list_sub_isLittleO hQ L hmem hdist hprod hpair
  rcases L with _ | ⟨Γ₀, L'⟩
  · have hcnt : ∀ n : ℕ, qMethodMateCount Q {Γ | Γ ∈ ([] : List (SimpleGraph (Fin m)))} n = 0 := by
      intro n
      rw [qMethodMateCount_def, SimpleGraph.unlabeledCount_def]
      have hemp : IsEmpty {C : SimpleGraph.UnlabeledGraph n //
          SimpleGraph.liftUnlabeled
            (fun G ↦ HasCospectralMateViaMethod G Q {Γ | Γ ∈ ([] : List (SimpleGraph (Fin m)))})
            C} := by
        refine ⟨fun ⟨C, hC⟩ ↦ ?_⟩
        obtain ⟨G, _, hM⟩ := hC
        obtain ⟨Γ, hΓ, _⟩ := (hasCospectralMateViaMethod_iff G Q _).mp hM
        exact List.not_mem_nil hΓ
      exact Nat.card_of_isEmpty
    refine (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (0 : ℝ))).congr' ?_ ?_
    · filter_upwards with n
      have hcast : (qMethodMateCount Q {Γ | Γ ∈ ([] : List (SimpleGraph (Fin m)))} n : ℝ) = 0 := by
        exact_mod_cast hcnt n
      simp only [Pi.sub_apply, sub_self, hcast, List.map_nil, List.sum_nil, zero_mul]
    · filter_upwards with n
      simp
  · have : Finite (Γ₀ ≃g Γ₀) := Finite.of_injective _ RelIso.toEquiv_injective
    have hc₀_pos : (0 : ℝ) < 1 / (Nat.card (Γ₀.autQ Q) : ℝ) := by
      have := Nat.card_pos (α := Γ₀.autQ Q); positivity
    have hrest_nn : 0 ≤ (L'.map fun Γ ↦ (1 : ℝ) / (Nat.card (Γ.autQ Q) : ℝ)).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨Γ, _, rfl⟩ := List.mem_map.mp hx
        positivity
    have hc_pos : 0 < ((Γ₀ :: L').map fun Γ ↦ (1 : ℝ) / (Nat.card (Γ.autQ Q) : ℝ)).sum := by
      rw [List.map_cons, List.sum_cons]
      linarith
    have hres := ((Asymptotics.isLittleO_const_mul_right_iff hc_pos.ne').mpr hsub).isEquivalent
    have heq_rhs : (fun n ↦
        (((Γ₀ :: L').map fun Γ ↦ (1 : ℝ) / (Nat.card (Γ.autQ Q) : ℝ)).sum) * base n) =
        fun n ↦ (((Γ₀ :: L').map fun Γ ↦ (1 : ℝ) / (Nat.card (Γ.autQ Q) : ℝ)).sum) *
          (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
          (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
      ext n; dsimp [base]; ring
    rwa [heq_rhs] at hres

/-! ### 4. Orbit–Stabilizer Aggregation Across `respectingVecsStab` -/

/-- **Orbit–Stabilizer aggregation (Section 4.1)**: for any finite family
`ℬ : Finset (SimpleGraph (Fin m))` closed under `Q.respectingVecsStab` whose elements are
distinguishing mate-producing `Q`-switching graphs with `stab_Q`-invariant mate production,
`qMethodMateCount Q ℬ n ~ (|ℬ| / |stab_Q|) * |𝒱_Q|^(n - m) * g_{n - m}`. -/
theorem qMethodMateCount_asymptotic_of_stabQ_invariant {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : IsQSwitchingMatrix Q)
    (ℬ : Finset (SimpleGraph (Fin m)))
    (hmem : ∀ Γ ∈ ℬ, Γ ∈ switchingGraphs Q)
    (hdist : ∀ Γ ∈ ℬ, SimpleGraph.IsDistinguishing Q Γ)
    (hprod : ∀ Γ ∈ ℬ, ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ)
    (hclosed : ∀ Γ ∈ ℬ, ∀ σ ∈ SimpleGraph.respectingVecsStab Q, Γ.map σ.toEmbedding ∈ ℬ)
    (hinv : ∀ Γ ∈ ℬ, ∀ σ ∈ SimpleGraph.respectingVecsStab Q,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        HasCospectralMateViaQGamma G Q Γ ↔ HasCospectralMateViaQGamma G Q (Γ.map σ.toEmbedding)) :
    (fun n ↦ (qMethodMateCount Q (ℬ : Set (SimpleGraph (Fin m))) n : ℝ)) ~[atTop]
      fun n ↦ ((ℬ.card : ℝ) / (Nat.card (SimpleGraph.respectingVecsStab Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
  classical
  let B := {Γ : SimpleGraph (Fin m) // Γ ∈ ℬ}
  let S : Setoid B :=
    { r := fun x y ↦ AreStabQEquivalent Q x.1 y.1
      iseqv :=
        { refl := fun x ↦ AreStabQEquivalent.refl Q x.1
          symm := fun h ↦ AreStabQEquivalent.symm h
          trans := fun h₁ h₂ ↦ AreStabQEquivalent.trans h₁ h₂ } }
  let Ω := Quotient S
  let rep : Ω → B := Quotient.out
  let L : List (SimpleGraph (Fin m)) := (Finset.univ : Finset Ω).toList.map (fun ω ↦ (rep ω).1)
  have hL_mem : ∀ Γ ∈ L, Γ ∈ switchingGraphs Q := by
    intro Γ hΓ
    obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hΓ
    exact hmem (rep ω).1 (rep ω).2
  have hL_dist : ∀ Γ ∈ L, SimpleGraph.IsDistinguishing Q Γ := by
    intro Γ hΓ
    obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hΓ
    exact hdist (rep ω).1 (rep ω).2
  have hL_prod : ∀ Γ ∈ L, ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
      HasCospectralMateViaQGamma G Q Γ := by
    intro Γ hΓ
    obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hΓ
    exact hprod (rep ω).1 (rep ω).2
  have hL_pair : L.Pairwise (fun Γ₁ Γ₂ ↦ ¬ AreStabQEquivalent Q Γ₁ Γ₂) := by
    dsimp [L]
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {ω₁ ω₂} hne heq ↦ hne ?_)
      (Finset.nodup_toList (Finset.univ : Finset Ω))
    have hrel : S.r (rep ω₁) (rep ω₂) := heq
    rw [← Quotient.out_eq ω₁, ← Quotient.out_eq ω₂]
    exact Quotient.sound hrel
  have hcount_eq : ∀ n : ℕ,
      qMethodMateCount Q (ℬ : Set (SimpleGraph (Fin m))) n = qMethodMateCount Q {Γ | Γ ∈ L} n := by
    intro n
    rw [qMethodMateCount_def, qMethodMateCount_def]
    refine SimpleGraph.unlabeledCount_congr fun C ↦
      SimpleGraph.liftUnlabeled_congr (fun G ↦ ?_) C
    rw [hasCospectralMateViaMethod_iff, hasCospectralMateViaMethod_iff]
    refine ⟨fun ⟨Γ, hΓ, hGΓ⟩ ↦ ?_, fun ⟨Γ, hΓ, hGΓ⟩ ↦ ?_⟩
    · let x : B := ⟨Γ, hΓ⟩
      let ω : Ω := Quotient.mk S x
      have hrel : S.r (rep ω) x := Quotient.exact (Quotient.out_eq ω)
      obtain ⟨σ, hσ, hmap⟩ := hrel
      refine ⟨(rep ω).1, ?_, (hinv (rep ω).1 (rep ω).2 σ hσ n G).mpr ?_⟩
      · exact List.mem_map.mpr ⟨ω, Finset.mem_toList.mpr (Finset.mem_univ ω), rfl⟩
      · rwa [← hmap]
    · obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hΓ
      exact ⟨(rep ω).1, (rep ω).2, hGΓ⟩
  have horb : ∀ ω : Ω,
      Nat.card {x : B // Quotient.mk S x = ω} * Nat.card ((rep ω).1.autQ Q) =
        Nat.card (SimpleGraph.respectingVecsStab Q) := by
    intro ω
    let Γ₀ : SimpleGraph (Fin m) := (rep ω).1
    let Φ : SimpleGraph.respectingVecsStab Q → {x : B // Quotient.mk S x = ω} := fun σ ↦
      ⟨⟨Γ₀.map σ.1.toEmbedding, hclosed Γ₀ (rep ω).2 σ.1 σ.2⟩,
        (@Quotient.sound B S ⟨Γ₀.map σ.1.toEmbedding, hclosed Γ₀ (rep ω).2 σ.1 σ.2⟩ (rep ω)
          (AreStabQEquivalent.symm ⟨σ.1, σ.2, rfl⟩)).trans (Quotient.out_eq ω)⟩
    have hfib : ∀ y : {x : B // Quotient.mk S x = ω},
        Nonempty ({σ : SimpleGraph.respectingVecsStab Q // Φ σ = y} ≃ Γ₀.autQ Q) := by
      intro y
      have hrel : S.r (rep ω) y.1 := Quotient.exact ((Quotient.out_eq ω).trans y.2.symm)
      obtain ⟨σ₀, hσ₀, hy_eq⟩ := hrel
      refine ⟨
        { toFun := fun ⟨⟨σ, hσ⟩, hΦ⟩ ↦
            have hmap_eq : Γ₀.map σ.toEmbedding = Γ₀.map σ₀.toEmbedding := by
              have hval := congrArg (fun z : {x : B // Quotient.mk S x = ω} ↦ z.1.1) hΦ
              exact hval.trans hy_eq
            let τ : Equiv.Perm (Fin m) := σ₀⁻¹ * σ
            have hτ_adj : ∀ i j : Fin m, Γ₀.Adj (τ i) (τ j) ↔ Γ₀.Adj i j := fun i j ↦ by
              have hadj := congrArg (fun H : SimpleGraph (Fin m) ↦ H.Adj (σ i) (σ j)) hmap_eq
              rw [map_perm_adj_iff σ Γ₀ (σ i) (σ j),
                map_perm_adj_iff σ₀ Γ₀ (σ i) (σ j)] at hadj
              have h1 : σ⁻¹ (σ i) = i := by simp
              have h2 : σ⁻¹ (σ j) = j := by simp
              rw [h1, h2] at hadj
              exact hadj.symm.to_iff
            let τ_iso : Γ₀ ≃g Γ₀ :=
              { toEquiv := τ
                map_rel_iff' := fun {i j} ↦ hτ_adj i j }
            ⟨τ_iso, by
              rw [SimpleGraph.mem_autQ_iff_mapsTo]
              have hτ_stab : τ ∈ SimpleGraph.respectingVecsStab Q :=
                Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ₀) hσ
              exact (SimpleGraph.mem_respectingVecsStab_iff Q τ).mp hτ_stab⟩
          invFun := fun ⟨φ, hφ⟩ ↦
            have hφ_stab : φ.toEquiv ∈ SimpleGraph.respectingVecsStab Q :=
              (SimpleGraph.mem_respectingVecsStab_iff Q φ.toEquiv).mpr
                ((SimpleGraph.mem_autQ_iff_mapsTo Q Γ₀ φ).mp hφ)
            ⟨⟨σ₀ * φ.toEquiv, Subgroup.mul_mem _ hσ₀ hφ_stab⟩, by
              apply Subtype.ext
              apply Subtype.ext
              change Γ₀.map (σ₀ * φ.toEquiv).toEmbedding = y.1.1
              rw [hy_eq]
              ext u v
              rw [map_perm_adj_iff (σ₀ * φ.toEquiv) Γ₀ u v, map_perm_adj_iff σ₀ Γ₀ u v]
              have hsymm : (σ₀ * φ.toEquiv)⁻¹ u = φ.symm (σ₀⁻¹ u) := by
                rw [mul_inv_rev, Equiv.Perm.mul_apply]
                rfl
              have hsymm' : (σ₀ * φ.toEquiv)⁻¹ v = φ.symm (σ₀⁻¹ v) := by
                rw [mul_inv_rev, Equiv.Perm.mul_apply]
                rfl
              rw [hsymm, hsymm']
              exact φ.symm.map_rel_iff⟩
          left_inv := fun ⟨⟨σ, hσ⟩, hΦ⟩ ↦ by
            apply Subtype.ext
            apply Subtype.ext
            exact mul_inv_cancel_left σ₀ σ
          right_inv := fun ⟨φ, hφ⟩ ↦ by
            apply Subtype.ext
            ext x
            dsimp only
            simp [RelIso.coe_fn_mk] }⟩
    have hsigma : Nat.card (SimpleGraph.respectingVecsStab Q) =
        ∑ y : {x : B // Quotient.mk S x = ω},
          Nat.card {σ : SimpleGraph.respectingVecsStab Q // Φ σ = y} := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv Φ), Nat.card_sigma]
    rw [hsigma]
    have hconst : ∀ y : {x : B // Quotient.mk S x = ω},
        Nat.card {σ : SimpleGraph.respectingVecsStab Q // Φ σ = y} = Nat.card (Γ₀.autQ Q) :=
      fun y ↦ Nat.card_congr (hfib y).some
    simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card,
      Γ₀]
  have hstab_pos : (0 : ℝ) < Nat.card (SimpleGraph.respectingVecsStab Q) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hsum_card : (∑ ω : Ω, Nat.card {x : B // Quotient.mk S x = ω}) = ℬ.card := by
    have h1 : (∑ ω : Ω, Nat.card {x : B // Quotient.mk S x = ω}) = Nat.card B := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk S)), Nat.card_sigma]
    rw [h1, ← Fintype.card_eq_nat_card, Fintype.card_coe]
  have hcoeff_eq : (L.map fun Γ ↦ (1 : ℝ) / (Nat.card (Γ.autQ Q) : ℝ)).sum =
      (ℬ.card : ℝ) / (Nat.card (SimpleGraph.respectingVecsStab Q) : ℝ) := by
    dsimp [L]
    rw [List.map_map, Finset.sum_map_toList]
    have hterm : ∀ ω : Ω,
        (1 : ℝ) / (Nat.card ((rep ω).1.autQ Q) : ℝ) =
          (Nat.card {x : B // Quotient.mk S x = ω} : ℝ) /
            (Nat.card (SimpleGraph.respectingVecsStab Q) : ℝ) := by
      intro ω
      have : Finite ((rep ω).1 ≃g (rep ω).1) :=
        Finite.of_injective _ RelIso.toEquiv_injective
      have haut_pos : (0 : ℝ) < Nat.card ((rep ω).1.autQ Q) := Nat.cast_pos.mpr Nat.card_pos
      have horb_real : (Nat.card {x : B // Quotient.mk S x = ω} : ℝ) *
          (Nat.card ((rep ω).1.autQ Q) : ℝ) =
            (Nat.card (SimpleGraph.respectingVecsStab Q) : ℝ) := by
        exact_mod_cast horb ω
      field_simp [haut_pos.ne', hstab_pos.ne']
      linarith
    simp_rw [Function.comp_apply, hterm, ← Finset.sum_div]
    congr 1
    exact_mod_cast hsum_card
  have hasym' := qMethodMateCount_asymptotic_of_pairwise_not_stabQEquiv hQ L
    hL_mem hL_dist hL_prod hL_pair
  simp_rw [← hcount_eq, hcoeff_eq] at hasym'
  exact hasym'

/-- **Matrix-symmetry invariance**: if `σ, τ : Equiv.Perm (Fin m)` satisfy
`Qᵀ * σ.permMatrix ℝ = τ.permMatrix ℝ * Qᵀ` with `Q` orthogonal, then
`σ ∈ SimpleGraph.respectingVecsStab Q`,
`Γ ∈ switchingGraphs Q ↔ Γ.map σ.toEmbedding ∈ switchingGraphs Q`, and
`HasCospectralMateViaQGamma G Q Γ ↔ HasCospectralMateViaQGamma G Q (Γ.map σ.toEmbedding)`. -/
theorem hasCospectralMateViaQGamma_map_of_permMatrix_conj {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {σ τ : Equiv.Perm (Fin m)} (hQστ : Qᵀ * σ.permMatrix ℝ = τ.permMatrix ℝ * Qᵀ) :
    σ ∈ SimpleGraph.respectingVecsStab Q ∧
      (∀ Γ : SimpleGraph (Fin m), Γ ∈ switchingGraphs Q ↔ Γ.map σ.toEmbedding ∈ switchingGraphs Q) ∧
      (∀ (Γ : SimpleGraph (Fin m)) (n : ℕ) (G : SimpleGraph (Fin n)),
        HasCospectralMateViaQGamma G Q Γ ↔
          HasCospectralMateViaQGamma G Q (Γ.map σ.toEmbedding)) := by
  classical
  have hQ_entry : ∀ a b : Fin m, Q (σ a) (τ b) = Q a b := by
    intro a b
    have h1 := congrFun (congrFun hQστ b) (σ a)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq] at h1
    rw [Finset.sum_eq_single a, Finset.sum_eq_single (τ b)] at h1
    · simp only [↓reduceIte, mul_one, one_mul] at h1
      exact h1.symm
    · intro k _ hk
      simp [Ne.symm hk]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ (τ b)))
    · intro k _ hk
      have hne : σ k ≠ σ a := fun h ↦ hk (σ.injective h)
      simp [hne]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ a))
  have hQ_entry_inv : ∀ a b : Fin m, Q (σ⁻¹ a) (τ⁻¹ b) = Q a b := fun a b ↦ by
    have := hQ_entry (σ⁻¹ a) (τ⁻¹ b)
    simpa using this.symm
  have hσ_stab : σ ∈ SimpleGraph.respectingVecsStab Q := by
    rw [SimpleGraph.mem_respectingVecsStab_iff]
    intro v hv
    rw [Matrix.mem_respectingVecs] at hv ⊢
    refine ⟨fun i ↦ hv.1 (σ⁻¹ i), fun i ↦ ?_⟩
    have hmul : (Qᵀ *ᵥ SimpleGraph.permVecAct σ v) i = (Qᵀ *ᵥ v) (τ⁻¹ i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, SimpleGraph.permVecAct_apply]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : σ⁻¹ (σ k) = k := by simp
      have hq : Q (σ k) i = Q k (τ⁻¹ i) := by
        simpa using hQ_entry k (τ⁻¹ i)
      rw [hk, hq]
    rw [hmul]
    exact hv.2 (τ⁻¹ i)
  have hdir : ∀ (σ' τ' : Equiv.Perm (Fin m)),
      (∀ a b : Fin m, Q (σ' a) (τ' b) = Q a b) →
      ∀ (Γ : SimpleGraph (Fin m)) (n : ℕ) (G : SimpleGraph (Fin n)),
        HasCospectralMateViaQGamma G Q Γ →
          HasCospectralMateViaQGamma G Q (Γ.map σ'.toEmbedding) := by
    intro σ' τ' h_ent Γ n G hmate
    rw [hasCospectralMateViaQGamma_iff_isEmpty_iso G hQ Γ] at hmate
    rw [hasCospectralMateViaQGamma_iff_isEmpty_iso G hQ (Γ.map σ'.toEmbedding)]
    obtain ⟨X, hGX, hemp⟩ := hmate
    let X' : Fin m ↪ Fin n := (σ'⁻¹).toEmbedding.trans X
    have hX'_apply : ∀ i : Fin m, X' i = X (σ'⁻¹ i) := fun _ ↦ rfl
    have hrange_eq : Set.range X' = Set.range X := by
      ext w
      simp only [Set.mem_range, hX'_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ'⁻¹ i, hi⟩, fun ⟨k, hk⟩ ↦ ⟨σ' k, by simpa using hk⟩⟩
    obtain ⟨hGX_com, hGX_sw_graph, hGX_out⟩ := SimpleGraph.hasQGammaSwitchingTuple_iff.mp hGX
    have hcom' : G.comap X' = Γ.map σ'.toEmbedding := by
      ext i j
      rw [SimpleGraph.comap_adj, hX'_apply i, hX'_apply j, map_perm_adj_iff]
      change (G.comap X).Adj (σ'⁻¹ i) (σ'⁻¹ j) ↔ Γ.Adj (σ'⁻¹ i) (σ'⁻¹ j)
      rw [hGX_com]
    have hsw_mat_eq : ∀ a b : Fin m,
        Matrix.switchedAdjMatrix Q (G.comap X') a b =
          Matrix.switchedAdjMatrix Q (G.comap X) (τ'⁻¹ a) (τ'⁻¹ b) := by
      intro a b
      simp only [Matrix.switchedAdjMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Equiv.sum_comp σ']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hq2 : Q (σ' k) b = Q k (τ'⁻¹ b) := by simpa using h_ent k (τ'⁻¹ b)
      rw [hq2]
      refine congrArg (· * Q k (τ'⁻¹ b)) ?_
      rw [← Equiv.sum_comp σ']
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hadj : (G.comap X').adjMatrix ℝ (σ' l) (σ' k) = (G.comap X).adjMatrix ℝ l k := by
        simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj, hX'_apply]
        have hl : σ'⁻¹ (σ' l) = l := by simp
        have hk : σ'⁻¹ (σ' k) = k := by simp
        rw [hl, hk]
      have hq1 : Q (σ' l) a = Q l (τ'⁻¹ a) := by simpa using h_ent l (τ'⁻¹ a)
      rw [hadj, hq1]
    have hsw_graph' : Matrix.IsSwitchingGraph Q (G.comap X') := by
      rw [Matrix.isSwitchingGraph_iff]
      refine ⟨fun a b ↦ ?_, ?_, fun a ↦ ?_⟩
      · rw [hsw_mat_eq a b]
        exact hGX_sw_graph.zero_or_one (τ'⁻¹ a) (τ'⁻¹ b)
      · ext a b
        rw [Matrix.transpose_apply, hsw_mat_eq b a, hsw_mat_eq a b]
        exact congrFun (congrFun hGX_sw_graph.symm (τ'⁻¹ a)) (τ'⁻¹ b)
      · rw [hsw_mat_eq a a]
        exact hGX_sw_graph.apply_diag (τ'⁻¹ a)
    have hout' : ∀ w ∉ Set.range X',
        (fun i ↦ if G.Adj (X' i) w then (1 : ℝ) else 0) ∈ Q.respectingVecs := by
      intro w hw
      have hwX : w ∉ Set.range X := by rwa [← hrange_eq]
      have hvec : (fun i ↦ if G.Adj (X' i) w then (1 : ℝ) else 0) =
          SimpleGraph.permVecAct σ' (fun k ↦ if G.Adj (X k) w then (1 : ℝ) else 0) := by
        ext i
        rw [SimpleGraph.permVecAct_apply, hX'_apply i]
      rw [hvec]
      have hσ'_stab : σ' ∈ SimpleGraph.respectingVecsStab Q := by
        rw [SimpleGraph.mem_respectingVecsStab_iff]
        intro v hv
        rw [Matrix.mem_respectingVecs] at hv ⊢
        refine ⟨fun i ↦ hv.1 (σ'⁻¹ i), fun i ↦ ?_⟩
        have hmul : (Qᵀ *ᵥ SimpleGraph.permVecAct σ' v) i = (Qᵀ *ᵥ v) (τ'⁻¹ i) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            SimpleGraph.permVecAct_apply]
          rw [← Equiv.sum_comp σ']
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : σ'⁻¹ (σ' k) = k := by simp
          have hq : Q (σ' k) i = Q k (τ'⁻¹ i) := by simpa using h_ent k (τ'⁻¹ i)
          rw [hk, hq]
        rw [hmul]
        exact hv.2 (τ'⁻¹ i)
      exact (SimpleGraph.mem_respectingVecsStab_iff Q σ').mp hσ'_stab (hGX_out w hwX)
    have hGX' : G.HasQGammaSwitchingTuple Q (Γ.map σ'.toEmbedding) X' :=
      SimpleGraph.hasQGammaSwitchingTuple_iff.mpr ⟨hcom', hsw_graph', hout'⟩
    let e_out : {w : Fin n // w ∉ Set.range X'} ≃ {w : Fin n // w ∉ Set.range X} :=
      Equiv.subtypeEquiv (Equiv.refl (Fin n)) (fun w ↦ by simp [hrange_eq])
    let π : Fin n ≃ Fin n :=
      (SimpleGraph.splitEquiv X').symm.trans
        ((Equiv.sumCongr τ'⁻¹ e_out).trans (SimpleGraph.splitEquiv X))
    have hπ_in : ∀ i : Fin m, π (X' i) = X (τ'⁻¹ i) := fun i ↦ by
      dsimp [π]
      rw [← SimpleGraph.splitEquiv_inl X' i, Equiv.symm_apply_apply]
      simp [SimpleGraph.splitEquiv_inl]
    have hπ_out : ∀ w (hw : w ∉ Set.range X'), π w = w := fun w hw ↦ by
      dsimp [π]
      have h1 : (SimpleGraph.splitEquiv X').symm w = Sum.inr ⟨w, hw⟩ := by
        apply (SimpleGraph.splitEquiv X').injective
        rw [Equiv.apply_symm_apply, SimpleGraph.splitEquiv_inr]
      rw [h1]
      simp [e_out, SimpleGraph.splitEquiv_inr]
    have hπ_iso : G.qSwitch Q X' ≃g G.qSwitch Q X :=
      { toEquiv := π
        map_rel_iff' := fun {u v} ↦ by
          obtain ⟨s, rfl⟩ := (SimpleGraph.splitEquiv X').surjective u
          obtain ⟨t, rfl⟩ := (SimpleGraph.splitEquiv X').surjective v
          rcases s with i | ⟨w₁, hw₁⟩ <;> rcases t with j | ⟨w₂, hw₂⟩
          · rw [SimpleGraph.splitEquiv_inl, SimpleGraph.splitEquiv_inl, hπ_in i, hπ_in j]
            have h1 : (G.qSwitch Q X').Adj (X' i) (X' j) ↔
                (SimpleGraph.comap X' (G.qSwitch Q X')).Adj i j := Iff.rfl
            have h2 : (G.qSwitch Q X).Adj (X (τ'⁻¹ i)) (X (τ'⁻¹ j)) ↔
                (SimpleGraph.comap X (G.qSwitch Q X)).Adj (τ'⁻¹ i) (τ'⁻¹ j) := Iff.rfl
            rw [h1, h2, SimpleGraph.comap_qSwitch_adj_iff, SimpleGraph.comap_qSwitch_adj_iff,
              hsw_mat_eq i j, τ'⁻¹.injective.ne_iff]
          · rw [SimpleGraph.splitEquiv_inl, SimpleGraph.splitEquiv_inr, hπ_in i, hπ_out w₂ hw₂]
            have hw₂X : w₂ ∉ Set.range X := by rwa [← hrange_eq]
            rw [SimpleGraph.qSwitch_adj_tuple_outside G Q X' i hw₂,
              SimpleGraph.qSwitch_adj_tuple_outside G Q X (τ'⁻¹ i) hw₂X]
            have hmv : (Qᵀ *ᵥ fun k ↦ if G.Adj (X' k) w₂ then (1 : ℝ) else 0) i =
                (Qᵀ *ᵥ fun k ↦ if G.Adj (X k) w₂ then (1 : ℝ) else 0) (τ'⁻¹ i) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hX'_apply]
              rw [← Equiv.sum_comp σ']
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hk : σ'⁻¹ (σ' k) = k := by simp
              have hq : Q (σ' k) i = Q k (τ'⁻¹ i) := by simpa using h_ent k (τ'⁻¹ i)
              rw [hk, hq]
            rw [hmv]
          · rw [SimpleGraph.splitEquiv_inr, SimpleGraph.splitEquiv_inl, hπ_out w₁ hw₁, hπ_in j]
            dsimp only
            rw [SimpleGraph.adj_comm (G := G.qSwitch Q X),
              SimpleGraph.adj_comm (G := G.qSwitch Q X')]
            have hw₁X : w₁ ∉ Set.range X := by rwa [← hrange_eq]
            rw [SimpleGraph.qSwitch_adj_tuple_outside G Q X' j hw₁,
              SimpleGraph.qSwitch_adj_tuple_outside G Q X (τ'⁻¹ j) hw₁X]
            have hmv : (Qᵀ *ᵥ fun k ↦ if G.Adj (X' k) w₁ then (1 : ℝ) else 0) j =
                (Qᵀ *ᵥ fun k ↦ if G.Adj (X k) w₁ then (1 : ℝ) else 0) (τ'⁻¹ j) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hX'_apply]
              rw [← Equiv.sum_comp σ']
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hk : σ'⁻¹ (σ' k) = k := by simp
              have hq : Q (σ' k) j = Q k (τ'⁻¹ j) := by simpa using h_ent k (τ'⁻¹ j)
              rw [hk, hq]
            rw [hmv]
          · rw [SimpleGraph.splitEquiv_inr, SimpleGraph.splitEquiv_inr,
              hπ_out w₁ hw₁, hπ_out w₂ hw₂]
            have hw₁X : w₁ ∉ Set.range X := by rwa [← hrange_eq]
            have hw₂X : w₂ ∉ Set.range X := by rwa [← hrange_eq]
            rw [SimpleGraph.qSwitch_adj_outside G Q X' hw₁ hw₂,
              SimpleGraph.qSwitch_adj_outside G Q X hw₁X hw₂X] }
    exact ⟨X', hGX', ⟨fun e ↦ hemp.false (e.trans hπ_iso)⟩⟩
  have hsw_dir : ∀ (σ' τ' : Equiv.Perm (Fin m)),
      (∀ a b : Fin m, Q (σ' a) (τ' b) = Q a b) →
      ∀ Γ : SimpleGraph (Fin m),
        Γ ∈ switchingGraphs Q → Γ.map σ'.toEmbedding ∈ switchingGraphs Q := by
    intro σ' τ' h_ent Γ hΓ
    rw [mem_switchingGraphs_iff, Matrix.isSwitchingGraph_iff] at hΓ ⊢
    have hmat : ∀ a b : Fin m,
        Matrix.switchedAdjMatrix Q (Γ.map σ'.toEmbedding) a b =
          Matrix.switchedAdjMatrix Q Γ (τ'⁻¹ a) (τ'⁻¹ b) := by
      intro a b
      simp only [Matrix.switchedAdjMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Equiv.sum_comp σ']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hq2 : Q (σ' k) b = Q k (τ'⁻¹ b) := by simpa using h_ent k (τ'⁻¹ b)
      rw [hq2]
      refine congrArg (· * Q k (τ'⁻¹ b)) ?_
      rw [← Equiv.sum_comp σ']
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hadj : (Γ.map σ'.toEmbedding).adjMatrix ℝ (σ' l) (σ' k) = Γ.adjMatrix ℝ l k := by
        simp only [SimpleGraph.adjMatrix_apply, map_perm_adj_iff]
        have hl : σ'⁻¹ (σ' l) = l := by simp
        have hk : σ'⁻¹ (σ' k) = k := by simp
        rw [hl, hk]
      have hq1 : Q (σ' l) a = Q l (τ'⁻¹ a) := by simpa using h_ent l (τ'⁻¹ a)
      rw [hadj, hq1]
    refine ⟨fun a b ↦ ?_, ?_, fun a ↦ ?_⟩
    · rw [hmat a b]
      exact hΓ.zero_or_one (τ'⁻¹ a) (τ'⁻¹ b)
    · ext a b
      rw [Matrix.transpose_apply, hmat b a, hmat a b]
      exact congrFun (congrFun hΓ.symm (τ'⁻¹ a)) (τ'⁻¹ b)
    · rw [hmat a a]
      exact hΓ.apply_diag (τ'⁻¹ a)
  refine ⟨hσ_stab, fun Γ ↦ ⟨hsw_dir σ τ hQ_entry Γ, fun h ↦ ?_⟩,
    fun Γ n G ↦ ⟨hdir σ τ hQ_entry Γ n G, fun h ↦ ?_⟩⟩
  · have hback := hsw_dir σ⁻¹ τ⁻¹ hQ_entry_inv (Γ.map σ.toEmbedding) h
    have heq : (Γ.map σ.toEmbedding).map σ⁻¹.toEmbedding = Γ := by ext i j; simp
    rwa [heq] at hback
  · have hback := hdir σ⁻¹ τ⁻¹ hQ_entry_inv (Γ.map σ.toEmbedding) n G h
    have heq : (Γ.map σ.toEmbedding).map σ⁻¹.toEmbedding = Γ := by ext i j; simp
    rwa [heq] at hback

/-- **Total `Q`-switching mate asymptotic (`qMateCount_asymptotic`)**: when every `Γ ∈ ℬ_Q` is
distinguishing and mate-producing and `stab_Q` acts invariantly on `ℬ_Q` and mate production,
`qMateCount Q n ~ (|ℬ_Q| / |stab_Q|) * |𝒱_Q|^(n - m) * g_{n - m}` as `n → ∞`. -/
theorem qMateCount_asymptotic {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q)
    (hdist : ∀ Γ ∈ switchingGraphs Q, SimpleGraph.IsDistinguishing Q Γ)
    (hprod : ∀ Γ ∈ switchingGraphs Q,
      ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ)
    (hclosed : ∀ Γ ∈ switchingGraphs Q, ∀ σ ∈ SimpleGraph.respectingVecsStab Q,
      Γ.map σ.toEmbedding ∈ switchingGraphs Q)
    (hinv : ∀ Γ ∈ switchingGraphs Q, ∀ σ ∈ SimpleGraph.respectingVecsStab Q,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        HasCospectralMateViaQGamma G Q Γ ↔ HasCospectralMateViaQGamma G Q (Γ.map σ.toEmbedding)) :
    (fun n ↦ (qMateCount Q n : ℝ)) ~[atTop]
      fun n ↦ ((Nat.card (switchingGraphs Q) : ℝ) /
          (Nat.card (SimpleGraph.respectingVecsStab Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
  classical
  let hfin : (switchingGraphs Q).Finite := Set.toFinite (switchingGraphs Q)
  let ℬ : Finset (SimpleGraph (Fin m)) := hfin.toFinset
  have hℬ_coe : (ℬ : Set (SimpleGraph (Fin m))) = switchingGraphs Q := hfin.coe_toFinset
  have hℬ_card : (ℬ.card : ℝ) = (Nat.card (switchingGraphs Q) : ℝ) := by
    have h1 : Nat.card (switchingGraphs Q) = ℬ.card := by
      have he : ↥(switchingGraphs Q) ≃ ↥ℬ :=
        { toFun := fun x ↦ ⟨x.1, hfin.mem_toFinset.mpr x.2⟩
          invFun := fun x ↦ ⟨x.1, hfin.mem_toFinset.mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact_mod_cast h1.symm
  have hasym := qMethodMateCount_asymptotic_of_stabQ_invariant hQ ℬ
    (fun Γ hΓ ↦ hℬ_coe ▸ Finset.mem_coe.mpr hΓ)
    (fun Γ hΓ ↦ hdist Γ (hℬ_coe ▸ Finset.mem_coe.mpr hΓ))
    (fun Γ hΓ ↦ hprod Γ (hℬ_coe ▸ Finset.mem_coe.mpr hΓ))
    (fun Γ hΓ σ hσ ↦ by
      rw [← Finset.mem_coe, hℬ_coe] at hΓ ⊢
      exact hclosed Γ hΓ σ hσ)
    (fun Γ hΓ σ hσ n G ↦ hinv Γ (hℬ_coe ▸ Finset.mem_coe.mpr hΓ) σ hσ n G)
  have hcount : ∀ n : ℕ, qMateCount Q n = qMethodMateCount Q (ℬ : Set (SimpleGraph (Fin m))) n := by
    intro n
    rw [qMateCount_eq_qMethodMateCount_switchingGraphs, hℬ_coe]
  simp_rw [← hcount, hℬ_card] at hasym
  exact hasym

/-- **Total `Q`-switching mate asymptotic under matrix symmetries**: when every `Γ ∈ ℬ_Q` is
distinguishing and mate-producing and every `σ ∈ SimpleGraph.respectingVecsStab Q` extends to a
row/column permutation symmetry `Qᵀ * σ.permMatrix ℝ = τ.permMatrix ℝ * Qᵀ`,
`qMateCount Q n ~ (|ℬ_Q| / |stab_Q|) * |𝒱_Q|^(n - m) * g_{n - m}` as `n → ∞`. -/
theorem qMateCount_asymptotic_of_stabQ_matrixSymm {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsQSwitchingMatrix Q)
    (hdist : ∀ Γ ∈ switchingGraphs Q, SimpleGraph.IsDistinguishing Q Γ)
    (hprod : ∀ Γ ∈ switchingGraphs Q,
      ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), HasCospectralMateViaQGamma G Q Γ)
    (hsymm : ∀ σ ∈ SimpleGraph.respectingVecsStab Q,
      ∃ τ : Equiv.Perm (Fin m), Qᵀ * σ.permMatrix ℝ = τ.permMatrix ℝ * Qᵀ) :
    (fun n ↦ (qMateCount Q n : ℝ)) ~[atTop]
      fun n ↦ ((Nat.card (switchingGraphs Q) : ℝ) /
          (Nat.card (SimpleGraph.respectingVecsStab Q) : ℝ)) *
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) :=
  qMateCount_asymptotic hQ hdist hprod
    (fun Γ hΓ σ hσ ↦ by
      obtain ⟨τ, hQστ⟩ := hsymm σ hσ
      exact ((hasCospectralMateViaQGamma_map_of_permMatrix_conj
        hQ.mem_orthogonalGroup hQστ).2.1 Γ).mp hΓ)
    (fun Γ _ σ hσ n G ↦ by
      obtain ⟨τ, hQστ⟩ := hsymm σ hσ
      exact (hasCospectralMateViaQGamma_map_of_permMatrix_conj
        hQ.mem_orthogonalGroup hQστ).2.2 Γ n G)

end Papers.arxiv_2503_08627
