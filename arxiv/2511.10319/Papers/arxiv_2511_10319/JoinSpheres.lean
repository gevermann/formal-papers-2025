module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Mukherjee, Pritam Chandra Pramanik,
   "Combinatorial degree version of a generalized $\mathbb{Z}_p$-Tucker's lemma with a
   combinatorial proof", arXiv:2511.10319v1, https://arxiv.org/abs/2511.10319v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10319.JoinVectorField

/-!
# Joins of Combinatorial Spheres and `ℤ_p`-Combinatorial Spheres

Formalizes Proposition `p4.12` and iterated joins of `ℤ_p`-combinatorial spheres for Section 4
of arXiv:2511.10319:

- Acyclicity of `joinVectorField` and Proposition `p4.12`: the join `K.join L` of a combinatorial
  `d₁`-sphere `K` and a combinatorial `d₂`-sphere `L` is a combinatorial `(d₁ + d₂ + 1)`-sphere
  (`IsFormanSphere.join`).
- Join preservation for `ℤ_p`-combinatorial spheres (`IsZpCombinatorialSphere.join`).
- Finite iterated joins `multiJoin` over `Fin (n + 1)` for the `m`-fold join
  `S₁ * S₂ * ⋯ * S_m` in Theorems `t1.8` and `t1.9`.

## Source correspondence

- `Hopf-trace_JV_.tex`: `p4.12` (L980–1038), iterated join in
  `t1.8` and `t1.9` (L161–173, L1040).
-/

public section

open Finset TauCeti PreAbstractSimplicialComplex

namespace Papers.arxiv_2511_10319

/-! ### 1. Proposition `p4.12`: Join of Combinatorial Spheres -/

section FormanSphereJoin

/-- Helper: turn a cyclically-stepped projection of a closed `W`-trajectory into a closed
`V₀`-trajectory, contradicting `hV₀ : V₀.IsGradient`. -/
private theorem join_proj_closed_contra {α β γ : Type*}
    {M₁ : PreAbstractSimplicialComplex (α ⊕ β)} {W₁ : M₁.FormanVectorField}
    {M₀ : PreAbstractSimplicialComplex γ} {V₀ : M₀.FormanVectorField} (hV₀ : V₀.IsGradient)
    {q : ℕ} (P : W₁.VTrajectory q) (hpos : 0 < P.len) (hclosed : P.term = P.init)
    (proj : Finset (α ⊕ β) → Finset γ) (i₀ : Fin P.len) {q₀ : ℕ} (hq₀ : 0 < q₀)
    (hcb : ∀ m : Fin (P.len + 1),
      (proj (P.beta (⟨(i₀.1 + m.1) % P.len, Nat.mod_lt _ hpos⟩ : Fin P.len).succ)).card =
        q₀ + 1)
    (hca : ∀ m : Fin P.len,
      (proj (P.alpha (⟨(i₀.1 + (m.1 + 1)) % P.len, Nat.mod_lt _ hpos⟩ : Fin P.len))).card = q₀)
    (hstep : ∀ k : ℕ,
      (proj (P.alpha (⟨(i₀.1 + k) % P.len, Nat.mod_lt _ hpos⟩ : Fin P.len)),
        proj (P.beta (⟨(i₀.1 + k) % P.len, Nat.mod_lt _ hpos⟩ : Fin P.len).succ)) ∈ V₀.pairs ∧
      proj (P.alpha (⟨(i₀.1 + (k + 1)) % P.len, Nat.mod_lt _ hpos⟩ : Fin P.len)) ⊂
        proj (P.beta (⟨(i₀.1 + k) % P.len, Nat.mod_lt _ hpos⟩ : Fin P.len).succ) ∧
      (proj (P.beta (⟨(i₀.1 + k) % P.len, Nat.mod_lt _ hpos⟩ : Fin P.len).succ) =
          proj (P.beta (⟨(i₀.1 + (k + 1)) % P.len, Nat.mod_lt _ hpos⟩ : Fin P.len).succ) →
        P.beta (⟨(i₀.1 + k) % P.len, Nat.mod_lt _ hpos⟩ : Fin P.len).succ =
          P.beta (⟨(i₀.1 + (k + 1)) % P.len, Nat.mod_lt _ hpos⟩ : Fin P.len).succ)) :
    False := by
  let nextIdx (i : Fin P.len) : Fin P.len :=
    if h : i.1 + 1 < P.len then ⟨i.1 + 1, h⟩ else ⟨0, hpos⟩
  let shiftIdx (k : ℕ) : Fin P.len := ⟨(i₀.1 + k) % P.len, Nat.mod_lt _ hpos⟩
  have hshift_zero : shiftIdx 0 = i₀ :=
    Fin.ext (by simp [shiftIdx, Nat.mod_eq_of_lt i₀.isLt])
  have hshift_len : shiftIdx P.len = i₀ :=
    Fin.ext (by simp [shiftIdx, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt])
  have hshift_succ : ∀ k : ℕ, shiftIdx (k + 1) = nextIdx (shiftIdx k) := by
    intro k
    dsimp only [shiftIdx, nextIdx]
    have hr : (i₀.1 + k) % P.len < P.len := Nat.mod_lt _ hpos
    split_ifs with hlt
    · ext; dsimp only
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt]
    · ext; dsimp only
      have heq : (i₀.1 + k) % P.len + 1 = P.len := by omega
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, heq, Nat.mod_self]
  have hnext_beta : ∀ i : Fin P.len, P.beta (nextIdx i).castSucc = P.beta i.succ := by
    intro i
    dsimp only [nextIdx]
    split_ifs with hlt
    · rfl
    · have heq : i.succ = Fin.last P.len := by
        ext; simp only [Fin.val_succ, Fin.val_last]; have := i.isLt; omega
      rw [heq, ← P.term_def, hclosed, P.init_def]
      rfl
  let P₀ : V₀.VTrajectory q₀ :=
    { len := P.len
      beta := fun m ↦ proj (P.beta (shiftIdx m.1).succ)
      alpha := fun m ↦ proj (P.alpha (shiftIdx (m.1 + 1)))
      beta_mem := fun m ↦ ⟨V₀.upper_mem (hstep m.1).1, hcb m⟩
      alpha_mem := fun m ↦
        ⟨V₀.lower_mem_of_nonempty (hstep (m.1 + 1)).1 (Finset.card_pos.mp (by
          change 0 < (proj (P.alpha (⟨(i₀.1 + (m.1 + 1)) % P.len, Nat.mod_lt _ hpos⟩ :
            Fin P.len))).card
          rw [hca m]
          exact hq₀)), hca m⟩
      paired := fun m ↦ by
        rw [Fin.val_succ]; exact (hstep (m.1 + 1)).1
      facet := fun m ↦ by
        rw [Fin.val_castSucc]; exact (hstep m.1).2.1
      ne_step := fun m heq ↦ by
        rw [Fin.val_castSucc, Fin.val_succ] at heq
        have hbeq := (hstep m.1).2.2 heq
        change P.beta (shiftIdx m.1).succ = P.beta (shiftIdx (m.1 + 1)).succ at hbeq
        rw [hshift_succ m.1, ← hnext_beta (shiftIdx m.1)] at hbeq
        exact P.ne_step (nextIdx (shiftIdx m.1)) hbeq }
  have hP₀closed : P₀.term = P₀.init := by
    rw [FormanVectorField.VTrajectory.term_def, FormanVectorField.VTrajectory.init_def]
    dsimp only [P₀]
    simp only [Fin.val_last, Fin.val_zero]
    rw [hshift_len, hshift_zero]
  exact hV₀ P₀ hpos hP₀closed

/-- Acyclicity of the five-step join vector field `joinVectorField` when `VK` and `VL` are
gradient vector fields. -/
theorem joinVectorField_isGradient {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {VK : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {VL : L.toPreAbstractSimplicialComplex.FormanVectorField}
    (hVKgrad : VK.IsGradient) (hVLgrad : VL.IsGradient)
    {γ₁ γ₂ : Finset α} {δ₁ δ₂ : Finset β}
    (hγ₁c : γ₁.card = 1) (hγ₂_ne_empty : γ₂ ≠ ∅) (hγne : γ₁ ≠ γ₂)
    (hδ₁c : δ₁.card = 1) (hδ₂_ne_empty : δ₂ ≠ ∅) (hδne : δ₁ ≠ δ₂)
    (hVKcrit : ∀ σ, VK.IsCritical σ ↔ σ = γ₁ ∨ σ = γ₂)
    (hVLcrit : ∀ τ, VL.IsCritical τ ↔ τ = δ₁ ∨ τ = δ₂) :
    (joinVectorField VK VL hγ₁c hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit).IsGradient := by
  classical
  let W := joinVectorField VK VL hγ₁c hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit
  let pairsSet := joinPairSet VK VL γ₁ δ₁ δ₂
  have hγ₁K : γ₁ ∈ K := ((hVKcrit γ₁).mpr (Or.inl rfl)).1
  have hpartner := fun {a b} (hab : (a, b) ∈ pairsSet) ↦
    joinPairSet_partner hγ₁c hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit hab
  have hWcrit : ∀ ω, W.IsCritical ω ↔
      ω = (∅ : Finset α).disjSum δ₁ ∨ ω = γ₂.disjSum δ₂ :=
    joinVectorField_isCritical_iff hγ₁c hγ₂_ne_empty hγne hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit
  intro q P hpos hclosed
  let nextIdx (i : Fin P.len) : Fin P.len :=
    if h : i.1 + 1 < P.len then ⟨i.1 + 1, h⟩ else ⟨0, hpos⟩
  let shiftIdx (i₀ : Fin P.len) (k : ℕ) : Fin P.len :=
    ⟨(i₀.1 + k) % P.len, Nat.mod_lt _ hpos⟩
  have hshift_zero : ∀ i₀ : Fin P.len, shiftIdx i₀ 0 = i₀ := fun i₀ ↦
    Fin.ext (by simp [shiftIdx, Nat.mod_eq_of_lt i₀.isLt])
  have hshift_len : ∀ i₀ : Fin P.len, shiftIdx i₀ P.len = i₀ := fun i₀ ↦
    Fin.ext (by simp [shiftIdx, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt])
  have hshift_succ : ∀ (i₀ : Fin P.len) (k : ℕ),
      shiftIdx i₀ (k + 1) = nextIdx (shiftIdx i₀ k) := by
    intro i₀ k
    dsimp only [shiftIdx, nextIdx]
    have hr : (i₀.1 + k) % P.len < P.len := Nat.mod_lt _ hpos
    split_ifs with hlt
    · ext; dsimp only
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt]
    · ext; dsimp only
      have heq : (i₀.1 + k) % P.len + 1 = P.len := by omega
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, heq, Nat.mod_self]
  have hnext_beta : ∀ i : Fin P.len, P.beta (nextIdx i).castSucc = P.beta i.succ := by
    intro i
    dsimp only [nextIdx]
    split_ifs with hlt
    · rfl
    · have heq : i.succ = Fin.last P.len := by
        ext; simp only [Fin.val_succ, Fin.val_last]; have := i.isLt; omega
      rw [heq, ← P.term_def, hclosed, P.init_def]
      rfl
  have hnot_reenter : ∀ (i : Fin P.len) {α' : Finset (α ⊕ β)},
      (α', P.beta i.succ) ∈ pairsSet → P.alpha (nextIdx i) ≠ α' := by
    intro i α' hpair' heq
    have h1 : (P.alpha (nextIdx i), P.beta (nextIdx i).succ) ∈ pairsSet :=
      (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx i))
    rw [heq] at h1
    have hbeq : P.beta (nextIdx i).succ = P.beta i.succ := (hpartner hpair').1 _ h1
    rw [← hnext_beta i] at hbeq
    exact P.ne_step (nextIdx i) hbeq.symm
  -- Step A: No step of `P` can lie in `W₁`
  have hno_W₁ : ∀ i : Fin P.len, (P.alpha i, P.beta i.succ) ∉ joinW₁ K δ₁ := by
    intro i hW₁
    rw [mem_joinW₁_iff] at hW₁
    obtain ⟨σ, hσK, hp⟩ := hW₁
    have ha : P.alpha i = σ.disjSum ∅ := congrArg Prod.fst hp
    have hb : P.beta i.succ = σ.disjSum δ₁ := congrArg Prod.snd hp
    have hfac : P.alpha (nextIdx i) ⊂ σ.disjSum δ₁ := by
      rw [← hb, ← hnext_beta i]; exact P.facet (nextIdx i)
    have hcard : (P.alpha (nextIdx i)).card + 1 = (σ.disjSum δ₁).card := by
      have h1 := (P.alpha_mem (nextIdx i)).2
      have h2 := (P.beta_mem i.succ).2
      rw [hb] at h2; omega
    have hαr : (P.alpha (nextIdx i)).toRight ⊆ δ₁ := (Finset.subset_disjSum.mp hfac.subset).2
    have hαl : (P.alpha (nextIdx i)).toLeft ⊆ σ := (Finset.subset_disjSum.mp hfac.subset).1
    have hsum_α : (P.alpha (nextIdx i)).toLeft.card + (P.alpha (nextIdx i)).toRight.card =
        (P.alpha (nextIdx i)).card := Finset.card_toLeft_add_card_toRight
    have hsum_b : σ.card + δ₁.card = (σ.disjSum δ₁).card := (Finset.card_disjSum σ δ₁).symm
    have hαlc_le := Finset.card_le_card hαl
    have hαrc_le := Finset.card_le_card hαr
    rcases Nat.eq_or_lt_of_le hαrc_le with hrc_eq | hrc_lt
    · have hreq : (P.alpha (nextIdx i)).toRight = δ₁ :=
        Finset.eq_of_subset_of_card_le hαr (by omega)
      obtain ⟨_, hαl_mem, _⟩ := AbstractSimplicialComplex.mem_join_iff.mp
        (P.alpha_mem (nextIdx i)).1
      have hmemW₁ :
          ((P.alpha (nextIdx i)).toLeft.disjSum (∅ : Finset β),
            (P.alpha (nextIdx i)).toLeft.disjSum δ₁) ∈ pairsSet :=
        mem_joinPairSet_iff.mpr (Or.inl (mem_joinW₁_iff.mpr ⟨_, hαl_mem, rfl⟩))
      have hαeq : P.alpha (nextIdx i) = (P.alpha (nextIdx i)).toLeft.disjSum δ₁ := by
        conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := P.alpha (nextIdx i))]
        rw [hreq]
      exact (hpartner hmemW₁).2.2.1 _ (show (_, P.beta (nextIdx i).succ) ∈ pairsSet from
        hαeq ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx i)))
    · have hr0 : (P.alpha (nextIdx i)).toRight = ∅ := Finset.card_eq_zero.mp (by omega)
      have hleq : (P.alpha (nextIdx i)).toLeft = σ :=
        Finset.eq_of_subset_of_card_le hαl (by omega)
      have hαeq : P.alpha (nextIdx i) = σ.disjSum (∅ : Finset β) := by
        conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := P.alpha (nextIdx i))]
        rw [hleq, hr0]
      exact hnot_reenter i (mem_joinPairSet_iff.mpr
        (Or.inl (mem_joinW₁_iff.mpr ⟨σ, hσK, hp⟩))) (hαeq.trans ha.symm)
  -- Step B: No step of `P` can lie in `W₄` at `γ₁`
  have hno_W₄_γ₁ : ∀ i₀ : Fin P.len, ∀ τ₀ τ₀' : Finset β,
      τ₀.Nonempty → (τ₀, τ₀') ∈ VL.pairs →
      P.alpha i₀ = γ₁.disjSum τ₀ → P.beta i₀.succ = γ₁.disjSum τ₀' → False := by
    intro i₀ τ₀ τ₀' hτ₀ne hτ₀VL ha₀ hb₀
    have hstep_γ₁ : ∀ (j : Fin P.len) {τ τ' : Finset β},
        τ.Nonempty → (τ, τ') ∈ VL.pairs →
        P.alpha j = γ₁.disjSum τ → P.beta j.succ = γ₁.disjSum τ' →
        ∃ τ₂ τ₂' : Finset β, τ₂.Nonempty ∧ (τ₂, τ₂') ∈ VL.pairs ∧
          P.alpha (nextIdx j) = γ₁.disjSum τ₂ ∧ P.beta (nextIdx j).succ = γ₁.disjSum τ₂' ∧
          τ₂ ⊂ τ' := by
      intro j τ τ' hτne hτVL _ hb
      have hfac : P.alpha (nextIdx j) ⊂ γ₁.disjSum τ' := by
        rw [← hb, ← hnext_beta j]; exact P.facet (nextIdx j)
      have hcard : (P.alpha (nextIdx j)).card + 1 = (γ₁.disjSum τ').card := by
        have h1 := (P.alpha_mem (nextIdx j)).2; have h2 := (P.beta_mem j.succ).2
        rw [hb] at h2; omega
      have hαl : (P.alpha (nextIdx j)).toLeft ⊆ γ₁ := (Finset.subset_disjSum.mp hfac.subset).1
      have hαr : (P.alpha (nextIdx j)).toRight ⊆ τ' := (Finset.subset_disjSum.mp hfac.subset).2
      have hsum_α : (P.alpha (nextIdx j)).toLeft.card + (P.alpha (nextIdx j)).toRight.card =
          (P.alpha (nextIdx j)).card := Finset.card_toLeft_add_card_toRight
      have hsum_b : γ₁.card + τ'.card = (γ₁.disjSum τ').card := (Finset.card_disjSum γ₁ τ').symm
      have hαlc_le := Finset.card_le_card hαl
      have hαrc_le := Finset.card_le_card hαr
      rcases Nat.eq_or_lt_of_le hαrc_le with hrc_eq | hrc_lt
      · exfalso
        have hreq : (P.alpha (nextIdx j)).toRight = τ' :=
          Finset.eq_of_subset_of_card_le hαr (by omega)
        have hl0 : (P.alpha (nextIdx j)).toLeft = ∅ := Finset.card_eq_zero.mp (by omega)
        have hmemW₂ : ((∅ : Finset α).disjSum τ, (∅ : Finset α).disjSum τ') ∈ pairsSet :=
          mem_joinPairSet_iff.mpr (Or.inr (Or.inl (mem_joinW₂_iff.mpr ⟨τ, τ', hτne, hτVL, rfl⟩)))
        have hαeq : P.alpha (nextIdx j) = (∅ : Finset α).disjSum τ' := by
          conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := P.alpha (nextIdx j))]
          rw [hl0, hreq]
        exact (hpartner hmemW₂).2.2.1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
          hαeq ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
      · have hleq : (P.alpha (nextIdx j)).toLeft = γ₁ :=
          Finset.eq_of_subset_of_card_le hαl (by omega)
        let τ₂ := (P.alpha (nextIdx j)).toRight
        have hαeq : P.alpha (nextIdx j) = γ₁.disjSum τ₂ := by
          conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := P.alpha (nextIdx j))]
          rw [hleq]
        have hτ'_card : τ'.card = τ.card + 1 := (VL.card_add_one_of_mem hτVL).symm
        have hτ_pos : 0 < τ.card := Finset.card_pos.mpr hτne
        have hτ₂_ne : τ₂.Nonempty := Finset.card_pos.mp (by
          change 0 < (P.alpha (nextIdx j)).toRight.card; omega)
        have hτ₂_ssub : τ₂ ⊂ τ' := Finset.ssubset_iff_subset_ne.mpr
          ⟨hαr, fun h ↦ by
            have h' : (P.alpha (nextIdx j)).toRight = τ' := h
            rw [h'] at hrc_lt; omega⟩
        have hτ₂L : τ₂ ∈ L := (L.isRelLowerSet_faces (VL.upper_mem hτVL)).2 hαr hτ₂_ne
        rcases VL.isCritical_or_isUpPaired_or_isDownPaired hτ₂L with hrc | hru | hrd
        · exfalso
          rcases (hVLcrit τ₂).mp hrc with hδ₁' | hδ₂'
          · have hmemW₁ : (γ₁.disjSum (∅ : Finset β), γ₁.disjSum δ₁) ∈ pairsSet :=
              mem_joinPairSet_iff.mpr (Or.inl (mem_joinW₁_iff.mpr ⟨γ₁, Or.inr hγ₁K, rfl⟩))
            have hαeq1 : P.alpha (nextIdx j) = γ₁.disjSum δ₁ := by rw [hαeq, hδ₁']
            exact (hpartner hmemW₁).2.2.1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
              hαeq1 ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
          · have hmemW₅ : ((∅ : Finset α).disjSum δ₂, γ₁.disjSum δ₂) ∈ pairsSet :=
              mem_joinPairSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (mem_joinW₅_iff.mpr rfl)))))
            have hαeq2 : P.alpha (nextIdx j) = γ₁.disjSum δ₂ := by rw [hαeq, hδ₂']
            exact (hpartner hmemW₅).2.2.1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
              hαeq2 ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
        · obtain ⟨_, τ₂', hVL₂⟩ := hru
          have hmemW₄ : (γ₁.disjSum τ₂, γ₁.disjSum τ₂') ∈ pairsSet :=
            mem_joinPairSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl
              (mem_joinW₄_iff.mpr
                ⟨γ₁, τ₂, τ₂', (hVKcrit γ₁).mpr (Or.inl rfl), hτ₂_ne, hVL₂, rfl⟩)))))
          have hb_next : P.beta (nextIdx j).succ = γ₁.disjSum τ₂' :=
            (hpartner hmemW₄).1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
              hαeq ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
          exact ⟨τ₂, τ₂', hτ₂_ne, hVL₂, hαeq, hb_next, hτ₂_ssub⟩
        · exfalso
          obtain ⟨_, τ₁, hτ₁ne, hVL₁⟩ := hrd
          have hmemW₄ : (γ₁.disjSum τ₁, γ₁.disjSum τ₂) ∈ pairsSet :=
            mem_joinPairSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl
              (mem_joinW₄_iff.mpr
                ⟨γ₁, τ₁, τ₂, (hVKcrit γ₁).mpr (Or.inl rfl), hτ₁ne, hVL₁, rfl⟩)))))
          exact (hpartner hmemW₄).2.2.1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
            hαeq ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
    have hseq : ∀ k : ℕ, ∃ (τ τ' : Finset β), τ.Nonempty ∧ (τ, τ') ∈ VL.pairs ∧
        P.alpha (shiftIdx i₀ k) = γ₁.disjSum τ ∧ P.beta (shiftIdx i₀ k).succ = γ₁.disjSum τ' := by
      intro k
      induction k with
      | zero => rw [hshift_zero]; exact ⟨τ₀, τ₀', hτ₀ne, hτ₀VL, ha₀, hb₀⟩
      | succ k ih =>
        obtain ⟨τ, τ', hτne, hτVL, hak, hbk⟩ := ih; rw [hshift_succ]
        obtain ⟨τ₂, τ₂', hτ₂ne, hτ₂VL, ha₂, hb₂, _⟩ := hstep_γ₁ (shiftIdx i₀ k) hτne hτVL hak hbk
        exact ⟨τ₂, τ₂', hτ₂ne, hτ₂VL, ha₂, hb₂⟩
    refine join_proj_closed_contra hVLgrad P hpos hclosed (fun ω : Finset (α ⊕ β) ↦ ω.toRight)
      i₀ (Finset.card_pos.mpr hτ₀ne) (fun m ↦ ?_) (fun m ↦ ?_) (fun k ↦ ?_)
    · obtain ⟨_, τ', _, hτVL, _, hbm⟩ := hseq m.1
      have h0 := VL.card_add_one_of_mem hτ₀VL; have hm := VL.card_add_one_of_mem hτVL
      have hlen_eq : (γ₁.disjSum τ₀').card = (γ₁.disjSum τ').card := by
        rw [← hb₀, ← hbm, (P.beta_mem i₀.succ).2, (P.beta_mem (shiftIdx i₀ m.1).succ).2]
      rw [Finset.card_disjSum, Finset.card_disjSum] at hlen_eq
      rw [hbm, Finset.toRight_disjSum]; omega
    · obtain ⟨τ, _, _, hτVL, ham, _⟩ := hseq (m.1 + 1)
      have hlen_eq : (γ₁.disjSum τ₀).card = (γ₁.disjSum τ).card := by
        rw [← ha₀, ← ham, (P.alpha_mem i₀).2, (P.alpha_mem (shiftIdx i₀ (m.1 + 1))).2]
      rw [Finset.card_disjSum, Finset.card_disjSum] at hlen_eq
      rw [ham, Finset.toRight_disjSum]; omega
    · obtain ⟨τ, τ', hτne, hτVL, hak, hbk⟩ := hseq k
      obtain ⟨τ₂, _, _, _, ha₂, _, hssub⟩ := hstep_γ₁ (shiftIdx i₀ k) hτne hτVL hak hbk
      refine ⟨?_, ?_, fun heq ↦ ?_⟩
      · rw [hak, hbk, Finset.toRight_disjSum, Finset.toRight_disjSum]; exact hτVL
      · change (P.alpha (shiftIdx i₀ (k + 1))).toRight ⊂ (P.beta (shiftIdx i₀ k).succ).toRight
        rw [hshift_succ, ha₂, hbk, Finset.toRight_disjSum, Finset.toRight_disjSum]; exact hssub
      · obtain ⟨_, τ₂', _, _, _, hbk2⟩ := hseq (k + 1)
        rw [hbk, hbk2, Finset.toRight_disjSum, Finset.toRight_disjSum] at heq
        rw [hbk, hbk2, heq]
  -- Step C: No step of `P` can lie in `W₅`
  have hno_W₅ : ∀ i : Fin P.len, (P.alpha i, P.beta i.succ) ∉ joinW₅ γ₁ δ₂ := by
    intro i hp
    rw [mem_joinW₅_iff] at hp
    have ha : P.alpha i = (∅ : Finset α).disjSum δ₂ := congrArg Prod.fst hp
    have hb : P.beta i.succ = γ₁.disjSum δ₂ := congrArg Prod.snd hp
    have hfac : P.alpha (nextIdx i) ⊂ γ₁.disjSum δ₂ := by
      rw [← hb, ← hnext_beta i]; exact P.facet (nextIdx i)
    have hcard : (P.alpha (nextIdx i)).card + 1 = (γ₁.disjSum δ₂).card := by
      have h1 := (P.alpha_mem (nextIdx i)).2
      have h2 := (P.beta_mem i.succ).2
      rw [hb] at h2; omega
    have hαl : (P.alpha (nextIdx i)).toLeft ⊆ γ₁ := (Finset.subset_disjSum.mp hfac.subset).1
    have hαr : (P.alpha (nextIdx i)).toRight ⊆ δ₂ := (Finset.subset_disjSum.mp hfac.subset).2
    have hsum_α : (P.alpha (nextIdx i)).toLeft.card + (P.alpha (nextIdx i)).toRight.card =
        (P.alpha (nextIdx i)).card := Finset.card_toLeft_add_card_toRight
    have hsum_b : γ₁.card + δ₂.card = (γ₁.disjSum δ₂).card := (Finset.card_disjSum γ₁ δ₂).symm
    have hαlc_le := Finset.card_le_card hαl
    have hαrc_le := Finset.card_le_card hαr
    rcases Nat.eq_or_lt_of_le hαlc_le with hlc_eq | hlc_lt
    · have hleq : (P.alpha (nextIdx i)).toLeft = γ₁ :=
        Finset.eq_of_subset_of_card_le hαl (by omega)
      by_cases hr0 : (P.alpha (nextIdx i)).toRight = ∅
      · have hmemW₁ : (γ₁.disjSum (∅ : Finset β), γ₁.disjSum δ₁) ∈ pairsSet :=
          mem_joinPairSet_iff.mpr (Or.inl (mem_joinW₁_iff.mpr ⟨γ₁, Or.inr hγ₁K, rfl⟩))
        have hαeq : P.alpha (nextIdx i) = γ₁.disjSum (∅ : Finset β) := by
          conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := P.alpha (nextIdx i))]
          rw [hleq, hr0]
        have hb_next : P.beta (nextIdx i).succ = γ₁.disjSum δ₁ :=
          (hpartner hmemW₁).1 _ (show (_, P.beta (nextIdx i).succ) ∈ pairsSet from
            hαeq ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx i)))
        exact hno_W₁ (nextIdx i) (mem_joinW₁_iff.mpr ⟨γ₁, Or.inr hγ₁K, Prod.ext hαeq hb_next⟩)
      · have hαr_ne : (P.alpha (nextIdx i)).toRight.Nonempty := Finset.nonempty_iff_ne_empty.mpr hr0
        obtain ⟨_, _, hαr_mem⟩ := AbstractSimplicialComplex.mem_join_iff.mp
          (P.alpha_mem (nextIdx i)).1
        have hαrL : (P.alpha (nextIdx i)).toRight ∈ L := hαr_mem.resolve_left hr0
        have hαeq : P.alpha (nextIdx i) = γ₁.disjSum (P.alpha (nextIdx i)).toRight := by
          conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := P.alpha (nextIdx i))]
          rw [hleq]
        rcases VL.isCritical_or_isUpPaired_or_isDownPaired hαrL with hrc | hru | hrd
        · rcases (hVLcrit (P.alpha (nextIdx i)).toRight).mp hrc with hδ₁' | hδ₂'
          · have hmemW₁ : (γ₁.disjSum (∅ : Finset β), γ₁.disjSum δ₁) ∈ pairsSet :=
              mem_joinPairSet_iff.mpr (Or.inl (mem_joinW₁_iff.mpr ⟨γ₁, Or.inr hγ₁K, rfl⟩))
            have hαeq1 : P.alpha (nextIdx i) = γ₁.disjSum δ₁ := by rw [hαeq, hδ₁']
            exact (hpartner hmemW₁).2.2.1 _ (show (_, P.beta (nextIdx i).succ) ∈ pairsSet from
              hαeq1 ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx i)))
          · have : (P.alpha (nextIdx i)).toRight.card = δ₂.card := by rw [hδ₂']
            omega
        · obtain ⟨_, τ', hVL⟩ := hru
          have hmemW₄ :
              (γ₁.disjSum (P.alpha (nextIdx i)).toRight, γ₁.disjSum τ') ∈ pairsSet :=
            mem_joinPairSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl
              (mem_joinW₄_iff.mpr ⟨γ₁, _, τ', (hVKcrit γ₁).mpr (Or.inl rfl), hαr_ne, hVL, rfl⟩)))))
          have hb_next : P.beta (nextIdx i).succ = γ₁.disjSum τ' :=
            (hpartner hmemW₄).1 _ (show (_, P.beta (nextIdx i).succ) ∈ pairsSet from
              hαeq ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx i)))
          exact hno_W₄_γ₁ (nextIdx i) _ τ' hαr_ne hVL hαeq hb_next
        · obtain ⟨_, τ₀, hτ₀ne, hVL⟩ := hrd
          have hmemW₄ :
              (γ₁.disjSum τ₀, γ₁.disjSum (P.alpha (nextIdx i)).toRight) ∈ pairsSet :=
            mem_joinPairSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl
              (mem_joinW₄_iff.mpr ⟨γ₁, τ₀, _, (hVKcrit γ₁).mpr (Or.inl rfl), hτ₀ne, hVL, rfl⟩)))))
          exact (hpartner hmemW₄).2.2.1 _ (show (_, P.beta (nextIdx i).succ) ∈ pairsSet from
            hαeq ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx i)))
    · have hl0 : (P.alpha (nextIdx i)).toLeft = ∅ := Finset.card_eq_zero.mp (by omega)
      have hreq : (P.alpha (nextIdx i)).toRight = δ₂ :=
        Finset.eq_of_subset_of_card_le hαr (by omega)
      have hαeq : P.alpha (nextIdx i) = (∅ : Finset α).disjSum δ₂ := by
        conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := P.alpha (nextIdx i))]
        rw [hl0, hreq]
      exact hnot_reenter i (mem_joinPairSet_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (mem_joinW₅_iff.mpr hp)))))) (hαeq.trans ha.symm)
  -- Step D: No step of `P` can lie in `W₂`
  have hno_W₂ : ∀ i₀ : Fin P.len, (P.alpha i₀, P.beta i₀.succ) ∉ joinW₂ (α := α) VL := by
    intro i₀ hW₂
    rw [mem_joinW₂_iff] at hW₂
    obtain ⟨τ₀, τ₀', hτ₀ne, hτ₀VL, hp₀⟩ := hW₂
    have ha₀ : P.alpha i₀ = (∅ : Finset α).disjSum τ₀ := congrArg Prod.fst hp₀
    have hb₀ : P.beta i₀.succ = (∅ : Finset α).disjSum τ₀' := congrArg Prod.snd hp₀
    have hstep_W₂ : ∀ (j : Fin P.len) {τ τ' : Finset β},
        τ.Nonempty → (τ, τ') ∈ VL.pairs →
        P.alpha j = (∅ : Finset α).disjSum τ → P.beta j.succ = (∅ : Finset α).disjSum τ' →
        ∃ τ₂ τ₂' : Finset β, τ₂.Nonempty ∧ (τ₂, τ₂') ∈ VL.pairs ∧
          P.alpha (nextIdx j) = (∅ : Finset α).disjSum τ₂ ∧
          P.beta (nextIdx j).succ = (∅ : Finset α).disjSum τ₂' ∧ τ₂ ⊂ τ' := by
      intro j τ τ' hτne hτVL _ hb
      have hfac : P.alpha (nextIdx j) ⊂ (∅ : Finset α).disjSum τ' := by
        rw [← hb, ← hnext_beta j]; exact P.facet (nextIdx j)
      have hcard : (P.alpha (nextIdx j)).card + 1 = ((∅ : Finset α).disjSum τ').card := by
        have h1 := (P.alpha_mem (nextIdx j)).2; have h2 := (P.beta_mem j.succ).2
        rw [hb] at h2; omega
      have hαl : (P.alpha (nextIdx j)).toLeft ⊆ ∅ := (Finset.subset_disjSum.mp hfac.subset).1
      have hαr : (P.alpha (nextIdx j)).toRight ⊆ τ' := (Finset.subset_disjSum.mp hfac.subset).2
      have hl0 : (P.alpha (nextIdx j)).toLeft = ∅ := Finset.subset_empty.mp hαl
      have hsum_α : (P.alpha (nextIdx j)).toLeft.card + (P.alpha (nextIdx j)).toRight.card =
          (P.alpha (nextIdx j)).card := Finset.card_toLeft_add_card_toRight
      have hsum_b : τ'.card = ((∅ : Finset α).disjSum τ').card := by
        simp
      let τ₂ := (P.alpha (nextIdx j)).toRight
      have hαeq : P.alpha (nextIdx j) = (∅ : Finset α).disjSum τ₂ := by
        conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := P.alpha (nextIdx j))]
        rw [hl0]
      have hτ'_card : τ'.card = τ.card + 1 := (VL.card_add_one_of_mem hτVL).symm
      have hτ_pos : 0 < τ.card := Finset.card_pos.mpr hτne
      have hτ₂_ne : τ₂.Nonempty := Finset.card_pos.mp (by
        change 0 < (P.alpha (nextIdx j)).toRight.card; rw [hl0, Finset.card_empty] at hsum_α; omega)
      have hτ₂_ssub : τ₂ ⊂ τ' := Finset.ssubset_iff_subset_ne.mpr ⟨hαr, fun h ↦ by
        have h' : (P.alpha (nextIdx j)).toRight = τ' := h
        rw [hl0, Finset.card_empty, h'] at hsum_α; omega⟩
      have hτ₂L : τ₂ ∈ L := (L.isRelLowerSet_faces (VL.upper_mem hτVL)).2 hαr hτ₂_ne
      rcases VL.isCritical_or_isUpPaired_or_isDownPaired hτ₂L with hrc | hru | hrd
      · exfalso
        rcases (hVLcrit τ₂).mp hrc with hδ₁' | hδ₂'
        · have hmemW₁ : ((∅ : Finset α).disjSum ∅, (∅ : Finset α).disjSum δ₁) ∈ pairsSet :=
            mem_joinPairSet_iff.mpr (Or.inl (mem_joinW₁_iff.mpr ⟨∅, Or.inl rfl, rfl⟩))
          have hαeq1 : P.alpha (nextIdx j) = (∅ : Finset α).disjSum δ₁ := by rw [hαeq, hδ₁']
          exact (hpartner hmemW₁).2.2.1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
            hαeq1 ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
        · have hmemW₅ : ((∅ : Finset α).disjSum δ₂, γ₁.disjSum δ₂) ∈ pairsSet :=
            mem_joinPairSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (mem_joinW₅_iff.mpr rfl)))))
          have hαeq2 : P.alpha (nextIdx j) = (∅ : Finset α).disjSum δ₂ := by rw [hαeq, hδ₂']
          have hb_next : P.beta (nextIdx j).succ = γ₁.disjSum δ₂ :=
            (hpartner hmemW₅).1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
              hαeq2 ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
          exact hno_W₅ (nextIdx j) (mem_joinW₅_iff.mpr (Prod.ext hαeq2 hb_next))
      · obtain ⟨_, τ₂', hVL₂⟩ := hru
        have hmemW₂ : ((∅ : Finset α).disjSum τ₂, (∅ : Finset α).disjSum τ₂') ∈ pairsSet :=
          mem_joinPairSet_iff.mpr
            (Or.inr (Or.inl (mem_joinW₂_iff.mpr ⟨τ₂, τ₂', hτ₂_ne, hVL₂, rfl⟩)))
        have hb_next : P.beta (nextIdx j).succ = (∅ : Finset α).disjSum τ₂' :=
          (hpartner hmemW₂).1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
            hαeq ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
        exact ⟨τ₂, τ₂', hτ₂_ne, hVL₂, hαeq, hb_next, hτ₂_ssub⟩
      · exfalso
        obtain ⟨_, τ₁, hτ₁ne, hVL₁⟩ := hrd
        have hmemW₂ : ((∅ : Finset α).disjSum τ₁, (∅ : Finset α).disjSum τ₂) ∈ pairsSet :=
          mem_joinPairSet_iff.mpr (Or.inr (Or.inl (mem_joinW₂_iff.mpr ⟨τ₁, τ₂, hτ₁ne, hVL₁, rfl⟩)))
        exact (hpartner hmemW₂).2.2.1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
          hαeq ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
    have hseq : ∀ k : ℕ, ∃ (τ τ' : Finset β), τ.Nonempty ∧ (τ, τ') ∈ VL.pairs ∧
        P.alpha (shiftIdx i₀ k) = (∅ : Finset α).disjSum τ ∧
        P.beta (shiftIdx i₀ k).succ = (∅ : Finset α).disjSum τ' := by
      intro k
      induction k with
      | zero => rw [hshift_zero]; exact ⟨τ₀, τ₀', hτ₀ne, hτ₀VL, ha₀, hb₀⟩
      | succ k ih =>
        obtain ⟨τ, τ', hτne, hτVL, hak, hbk⟩ := ih; rw [hshift_succ]
        obtain ⟨τ₂, τ₂', hτ₂ne, hτ₂VL, ha₂, hb₂, _⟩ := hstep_W₂ (shiftIdx i₀ k) hτne hτVL hak hbk
        exact ⟨τ₂, τ₂', hτ₂ne, hτ₂VL, ha₂, hb₂⟩
    refine join_proj_closed_contra hVLgrad P hpos hclosed (fun ω : Finset (α ⊕ β) ↦ ω.toRight)
      i₀ (Finset.card_pos.mpr hτ₀ne) (fun m ↦ ?_) (fun m ↦ ?_) (fun k ↦ ?_)
    · obtain ⟨_, τ', _, hτVL, _, hbm⟩ := hseq m.1
      have h0 := VL.card_add_one_of_mem hτ₀VL; have hm := VL.card_add_one_of_mem hτVL
      have hlen_eq : ((∅ : Finset α).disjSum τ₀').card = ((∅ : Finset α).disjSum τ').card := by
        rw [← hb₀, ← hbm, (P.beta_mem i₀.succ).2, (P.beta_mem (shiftIdx i₀ m.1).succ).2]
      rw [Finset.card_disjSum, Finset.card_disjSum] at hlen_eq
      rw [hbm, Finset.toRight_disjSum]; omega
    · obtain ⟨τ, _, _, hτVL, ham, _⟩ := hseq (m.1 + 1)
      have hlen_eq : ((∅ : Finset α).disjSum τ₀).card = ((∅ : Finset α).disjSum τ).card := by
        rw [← ha₀, ← ham, (P.alpha_mem i₀).2, (P.alpha_mem (shiftIdx i₀ (m.1 + 1))).2]
      rw [Finset.card_disjSum, Finset.card_disjSum] at hlen_eq
      rw [ham, Finset.toRight_disjSum]; omega
    · obtain ⟨τ, τ', hτne, hτVL, hak, hbk⟩ := hseq k
      obtain ⟨τ₂, _, _, _, ha₂, _, hssub⟩ := hstep_W₂ (shiftIdx i₀ k) hτne hτVL hak hbk
      refine ⟨?_, ?_, fun heq ↦ ?_⟩
      · rw [hak, hbk, Finset.toRight_disjSum, Finset.toRight_disjSum]; exact hτVL
      · change (P.alpha (shiftIdx i₀ (k + 1))).toRight ⊂ (P.beta (shiftIdx i₀ k).succ).toRight
        rw [hshift_succ, ha₂, hbk, Finset.toRight_disjSum, Finset.toRight_disjSum]; exact hssub
      · obtain ⟨_, τ₂', _, _, _, hbk2⟩ := hseq (k + 1)
        rw [hbk, hbk2, Finset.toRight_disjSum, Finset.toRight_disjSum] at heq
        rw [hbk, hbk2, heq]
  -- Step E: Every step lies in `W₃ ∪ W₄(γ₂)`, forcing `(P.alpha j).toRight.card` non-decreasing
  have hstep_W₃₄ : ∀ j : Fin P.len,
      (P.alpha j, P.beta j.succ) ∈ joinW₃ L VK δ₁ ∨
      ∃ τ τ' : Finset β, τ.Nonempty ∧ (τ, τ') ∈ VL.pairs ∧
        P.alpha j = γ₂.disjSum τ ∧ P.beta j.succ = γ₂.disjSum τ' := by
    intro j
    have hp := (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired j)
    rw [mem_joinPairSet_iff] at hp
    rcases hp with h1 | h2 | h3 | h4 | h5
    · exact (hno_W₁ j h1).elim
    · exact (hno_W₂ j h2).elim
    · exact Or.inl h3
    · rw [mem_joinW₄_iff] at h4
      obtain ⟨σ, τ, τ', hσc, hτne, hτVL, hp⟩ := h4
      have ha : P.alpha j = σ.disjSum τ := congrArg Prod.fst hp
      have hb : P.beta j.succ = σ.disjSum τ' := congrArg Prod.snd hp
      rcases (hVKcrit σ).mp hσc with rfl | rfl
      · exact (hno_W₄_γ₁ j τ τ' hτne hτVL ha hb).elim
      · exact Or.inr ⟨τ, τ', hτne, hτVL, ha, hb⟩
    · exact (hno_W₅ j h5).elim
  have htoRight_mono : ∀ j : Fin P.len,
      (P.alpha j).toRight.card ≤ (P.alpha (nextIdx j)).toRight.card := by
    intro j
    rcases hstep_W₃₄ j with hW₃ | ⟨τ, τ', hτne, hτVL, ha, hb⟩
    · rw [mem_joinW₃_iff] at hW₃
      obtain ⟨σ, σ', τ, hσne, hσVK, hτL, hτδ₁, hp⟩ := hW₃
      have ha : P.alpha j = σ.disjSum τ := congrArg Prod.fst hp
      have hb : P.beta j.succ = σ'.disjSum τ := congrArg Prod.snd hp
      have hfac : P.alpha (nextIdx j) ⊂ σ'.disjSum τ := by
        rw [← hb, ← hnext_beta j]; exact P.facet (nextIdx j)
      have hcard : (P.alpha (nextIdx j)).card + 1 = (σ'.disjSum τ).card := by
        have h1 := (P.alpha_mem (nextIdx j)).2; have h2 := (P.beta_mem j.succ).2
        rw [hb] at h2; omega
      have hαl : (P.alpha (nextIdx j)).toLeft ⊆ σ' := (Finset.subset_disjSum.mp hfac.subset).1
      have hαr : (P.alpha (nextIdx j)).toRight ⊆ τ := (Finset.subset_disjSum.mp hfac.subset).2
      have hsum_α : (P.alpha (nextIdx j)).toLeft.card + (P.alpha (nextIdx j)).toRight.card =
          (P.alpha (nextIdx j)).card := Finset.card_toLeft_add_card_toRight
      have hsum_b : σ'.card + τ.card = (σ'.disjSum τ).card := (Finset.card_disjSum σ' τ).symm
      have hαlc_le := Finset.card_le_card hαl
      have hαrc_le := Finset.card_le_card hαr
      rcases Nat.eq_or_lt_of_le hαrc_le with hrc_eq | hrc_lt
      · rw [ha, Finset.toRight_disjSum, hrc_eq]
      · exfalso
        have hleq : (P.alpha (nextIdx j)).toLeft = σ' :=
          Finset.eq_of_subset_of_card_le hαl (by omega)
        let τ₂ := (P.alpha (nextIdx j)).toRight
        have hαeq : P.alpha (nextIdx j) = σ'.disjSum τ₂ := by
          conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := P.alpha (nextIdx j))]
          rw [hleq]
        by_cases hτ₂0 : τ₂ = ∅
        · have hσ'K : σ' ∈ K := VK.upper_mem hσVK
          have hmemW₁ : (σ'.disjSum (∅ : Finset β), σ'.disjSum δ₁) ∈ pairsSet :=
            mem_joinPairSet_iff.mpr (Or.inl (mem_joinW₁_iff.mpr ⟨σ', Or.inr hσ'K, rfl⟩))
          have hαeq0 : P.alpha (nextIdx j) = σ'.disjSum (∅ : Finset β) := by rw [hαeq, hτ₂0]
          have hb0 := (hpartner hmemW₁).1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
            hαeq0 ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
          exact hno_W₁ (nextIdx j) (mem_joinW₁_iff.mpr ⟨σ', Or.inr hσ'K, Prod.ext hαeq0 hb0⟩)
        · have hτ₂_ne : τ₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hτ₂0
          have hτ₂L : τ₂ ∈ L := (L.isRelLowerSet_faces hτL).2 hαr hτ₂_ne
          by_cases hτ₂δ₁ : τ₂ = δ₁
          · have hσ'K : σ' ∈ K := VK.upper_mem hσVK
            have hmemW₁ : (σ'.disjSum (∅ : Finset β), σ'.disjSum δ₁) ∈ pairsSet :=
              mem_joinPairSet_iff.mpr (Or.inl (mem_joinW₁_iff.mpr ⟨σ', Or.inr hσ'K, rfl⟩))
            have hαeq1 : P.alpha (nextIdx j) = σ'.disjSum δ₁ := by rw [hαeq, hτ₂δ₁]
            exact (hpartner hmemW₁).2.2.1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
              hαeq1 ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
          · have hmemW₃ : (σ.disjSum τ₂, σ'.disjSum τ₂) ∈ pairsSet :=
              mem_joinPairSet_iff.mpr (Or.inr (Or.inr (Or.inl
                (mem_joinW₃_iff.mpr ⟨σ, σ', τ₂, hσne, hσVK, hτ₂L, hτ₂δ₁, rfl⟩))))
            exact (hpartner hmemW₃).2.2.1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
              hαeq ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
    · have hfac : P.alpha (nextIdx j) ⊂ γ₂.disjSum τ' := by
        rw [← hb, ← hnext_beta j]; exact P.facet (nextIdx j)
      have hcard : (P.alpha (nextIdx j)).card + 1 = (γ₂.disjSum τ').card := by
        have h1 := (P.alpha_mem (nextIdx j)).2; have h2 := (P.beta_mem j.succ).2
        rw [hb] at h2; omega
      have hαl : (P.alpha (nextIdx j)).toLeft ⊆ γ₂ := (Finset.subset_disjSum.mp hfac.subset).1
      have hsum_α : (P.alpha (nextIdx j)).toLeft.card + (P.alpha (nextIdx j)).toRight.card =
          (P.alpha (nextIdx j)).card := Finset.card_toLeft_add_card_toRight
      have hsum_b : γ₂.card + τ'.card = (γ₂.disjSum τ').card := (Finset.card_disjSum γ₂ τ').symm
      have hτ'_card := VL.card_add_one_of_mem hτVL
      have hαlc_le := Finset.card_le_card hαl
      rw [ha, Finset.toRight_disjSum]
      omega
  have htoRight_eq : ∀ j : Fin P.len,
      (P.alpha (nextIdx j)).toRight.card = (P.alpha j).toRight.card := by
    intro j
    have hmono : ∀ a b : ℕ, a ≤ b →
        (P.alpha (shiftIdx j a)).toRight.card ≤ (P.alpha (shiftIdx j b)).toRight.card := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, hshift_succ]
        exact (ih (Nat.le_add_right a d)).trans (htoRight_mono (shiftIdx j (a + d)))
    have h1 := hmono 0 1 (Nat.zero_le 1)
    have h2 := hmono 1 P.len hpos
    rw [hshift_zero] at h1
    rw [hshift_len] at h2
    have h1' : (P.alpha j).toRight.card ≤ (P.alpha (nextIdx j)).toRight.card := by
      simpa only [hshift_succ, hshift_zero] using h1
    have h2' : (P.alpha (nextIdx j)).toRight.card ≤ (P.alpha j).toRight.card := by
      simpa only [hshift_succ, hshift_zero] using h2
    omega
  -- Step F: Eliminate `W₄(γ₂)` using constant `.toRight.card`
  have hno_W₄_γ₂ : ∀ i₀ : Fin P.len, ∀ τ₀ τ₀' : Finset β,
      τ₀.Nonempty → (τ₀, τ₀') ∈ VL.pairs →
      P.alpha i₀ = γ₂.disjSum τ₀ → P.beta i₀.succ = γ₂.disjSum τ₀' → False := by
    intro i₀ τ₀ τ₀' hτ₀ne hτ₀VL ha₀ hb₀
    have hstep_γ₂ : ∀ (j : Fin P.len) {τ τ' : Finset β},
        τ.Nonempty → (τ, τ') ∈ VL.pairs →
        P.alpha j = γ₂.disjSum τ → P.beta j.succ = γ₂.disjSum τ' →
        ∃ τ₂ τ₂' : Finset β, τ₂.Nonempty ∧ (τ₂, τ₂') ∈ VL.pairs ∧
          P.alpha (nextIdx j) = γ₂.disjSum τ₂ ∧ P.beta (nextIdx j).succ = γ₂.disjSum τ₂' ∧
          τ₂ ⊂ τ' := by
      intro j τ τ' hτne hτVL ha hb
      have hfac : P.alpha (nextIdx j) ⊂ γ₂.disjSum τ' := by
        rw [← hb, ← hnext_beta j]; exact P.facet (nextIdx j)
      have hcard : (P.alpha (nextIdx j)).card + 1 = (γ₂.disjSum τ').card := by
        have h1 := (P.alpha_mem (nextIdx j)).2; have h2 := (P.beta_mem j.succ).2
        rw [hb] at h2; omega
      have hαl : (P.alpha (nextIdx j)).toLeft ⊆ γ₂ := (Finset.subset_disjSum.mp hfac.subset).1
      have hαr : (P.alpha (nextIdx j)).toRight ⊆ τ' := (Finset.subset_disjSum.mp hfac.subset).2
      have hsum_α : (P.alpha (nextIdx j)).toLeft.card + (P.alpha (nextIdx j)).toRight.card =
          (P.alpha (nextIdx j)).card := Finset.card_toLeft_add_card_toRight
      have hsum_b : γ₂.card + τ'.card = (γ₂.disjSum τ').card := (Finset.card_disjSum γ₂ τ').symm
      have hτ'_card := VL.card_add_one_of_mem hτVL
      have hcard_eq : (P.alpha (nextIdx j)).toRight.card = τ.card := by
        have h := htoRight_eq j
        rwa [ha, Finset.toRight_disjSum] at h
      have hleq : (P.alpha (nextIdx j)).toLeft = γ₂ :=
        Finset.eq_of_subset_of_card_le hαl (by omega)
      rcases hstep_W₃₄ (nextIdx j) with hW₃ | ⟨τ₂, τ₂', hτ₂ne, hτ₂VL, ha₂, hb₂⟩
      · exfalso
        rw [mem_joinW₃_iff] at hW₃
        obtain ⟨σ₂, σ₂', _, _, hσ₂VK, _, _, hp₂⟩ := hW₃
        have hσ₂eq : γ₂ = σ₂ := by
          have h := congrArg (fun ω ↦ ω.toLeft) (congrArg Prod.fst hp₂)
          rw [Finset.toLeft_disjSum] at h
          exact hleq.symm.trans h
        subst hσ₂eq
        rcases ((hVKcrit γ₂).mpr (Or.inr rfl)).2 with hnone | hemp
        · exact (hnone γ₂ σ₂' hσ₂VK).1 rfl
        · exact VK.not_paired_both hemp hσ₂VK
      · have hτ₂_ssub : τ₂ ⊂ τ' := by
          have hsub : τ₂ ⊆ τ' := by
            have h := congrArg (fun ω ↦ ω.toRight) ha₂
            rw [Finset.toRight_disjSum] at h
            exact h ▸ hαr
          have hcard_lt : τ₂.card < τ'.card := by
            have h := congrArg (fun ω ↦ ω.toRight.card) ha₂
            rw [Finset.toRight_disjSum] at h
            omega
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [heq] at hcard_lt; omega⟩
        exact ⟨τ₂, τ₂', hτ₂ne, hτ₂VL, ha₂, hb₂, hτ₂_ssub⟩
    have hseq : ∀ k : ℕ, ∃ (τ τ' : Finset β), τ.Nonempty ∧ (τ, τ') ∈ VL.pairs ∧
        P.alpha (shiftIdx i₀ k) = γ₂.disjSum τ ∧ P.beta (shiftIdx i₀ k).succ = γ₂.disjSum τ' := by
      intro k
      induction k with
      | zero => rw [hshift_zero]; exact ⟨τ₀, τ₀', hτ₀ne, hτ₀VL, ha₀, hb₀⟩
      | succ k ih =>
        obtain ⟨τ, τ', hτne, hτVL, hak, hbk⟩ := ih; rw [hshift_succ]
        obtain ⟨τ₂, τ₂', hτ₂ne, hτ₂VL, ha₂, hb₂, _⟩ := hstep_γ₂ (shiftIdx i₀ k) hτne hτVL hak hbk
        exact ⟨τ₂, τ₂', hτ₂ne, hτ₂VL, ha₂, hb₂⟩
    refine join_proj_closed_contra hVLgrad P hpos hclosed (fun ω : Finset (α ⊕ β) ↦ ω.toRight)
      i₀ (Finset.card_pos.mpr hτ₀ne) (fun m ↦ ?_) (fun m ↦ ?_) (fun k ↦ ?_)
    · obtain ⟨_, τ', _, hτVL, _, hbm⟩ := hseq m.1
      have h0 := VL.card_add_one_of_mem hτ₀VL; have hm := VL.card_add_one_of_mem hτVL
      have hlen_eq : (γ₂.disjSum τ₀').card = (γ₂.disjSum τ').card := by
        rw [← hb₀, ← hbm, (P.beta_mem i₀.succ).2, (P.beta_mem (shiftIdx i₀ m.1).succ).2]
      rw [Finset.card_disjSum, Finset.card_disjSum] at hlen_eq
      rw [hbm, Finset.toRight_disjSum]; omega
    · obtain ⟨τ, _, _, hτVL, ham, _⟩ := hseq (m.1 + 1)
      have hlen_eq : (γ₂.disjSum τ₀).card = (γ₂.disjSum τ).card := by
        rw [← ha₀, ← ham, (P.alpha_mem i₀).2, (P.alpha_mem (shiftIdx i₀ (m.1 + 1))).2]
      rw [Finset.card_disjSum, Finset.card_disjSum] at hlen_eq
      rw [ham, Finset.toRight_disjSum]; omega
    · obtain ⟨τ, τ', hτne, hτVL, hak, hbk⟩ := hseq k
      obtain ⟨τ₂, _, _, _, ha₂, _, hssub⟩ := hstep_γ₂ (shiftIdx i₀ k) hτne hτVL hak hbk
      refine ⟨?_, ?_, fun heq ↦ ?_⟩
      · rw [hak, hbk, Finset.toRight_disjSum, Finset.toRight_disjSum]; exact hτVL
      · change (P.alpha (shiftIdx i₀ (k + 1))).toRight ⊂ (P.beta (shiftIdx i₀ k).succ).toRight
        rw [hshift_succ, ha₂, hbk, Finset.toRight_disjSum, Finset.toRight_disjSum]; exact hssub
      · obtain ⟨_, τ₂', _, _, _, hbk2⟩ := hseq (k + 1)
        rw [hbk, hbk2, Finset.toRight_disjSum, Finset.toRight_disjSum] at heq
        rw [hbk, hbk2, heq]
  -- Step G: Every step of `P` lies in `W₃`, projecting to a closed `VK`-trajectory
  have hall_W₃ : ∀ j : Fin P.len, (P.alpha j, P.beta j.succ) ∈ joinW₃ L VK δ₁ := by
    intro j
    rcases hstep_W₃₄ j with hW₃ | ⟨τ, τ', hτne, hτVL, ha, hb⟩
    · exact hW₃
    · exact (hno_W₄_γ₂ j τ τ' hτne hτVL ha hb).elim
  let i₀ : Fin P.len := ⟨0, hpos⟩
  have hW₃_i₀ := hall_W₃ i₀
  rw [mem_joinW₃_iff] at hW₃_i₀
  obtain ⟨σ₀, σ₀', τ₀, hσ₀ne, hσ₀VK, _, _, hp₀⟩ := hW₃_i₀
  have ha₀ : P.alpha i₀ = σ₀.disjSum τ₀ := congrArg Prod.fst hp₀
  have hb₀ : P.beta i₀.succ = σ₀'.disjSum τ₀ := congrArg Prod.snd hp₀
  have hstep_W₃ : ∀ (j : Fin P.len) {σ σ' : Finset α},
      σ.Nonempty → (σ, σ') ∈ VK.pairs →
      P.alpha j = σ.disjSum τ₀ → P.beta j.succ = σ'.disjSum τ₀ →
      ∃ (σ₂ σ₂' : Finset α), σ₂.Nonempty ∧ (σ₂, σ₂') ∈ VK.pairs ∧
        P.alpha (nextIdx j) = σ₂.disjSum τ₀ ∧ P.beta (nextIdx j).succ = σ₂'.disjSum τ₀ ∧
        σ₂ ⊂ σ' := by
    intro j σ σ' hσne hσVK _ hb
    have hW₃_next := hall_W₃ (nextIdx j)
    rw [mem_joinW₃_iff] at hW₃_next
    obtain ⟨σ₂, σ₂', τ₂, hσ₂ne, hσ₂VK, hτ₂L, hτ₂δ₁, hp₂⟩ := hW₃_next
    have hfac : P.alpha (nextIdx j) ⊂ σ'.disjSum τ₀ := by
      rw [← hb, ← hnext_beta j]; exact P.facet (nextIdx j)
    have hcard : (P.alpha (nextIdx j)).card + 1 = (σ'.disjSum τ₀).card := by
      have h1 := (P.alpha_mem (nextIdx j)).2; have h2 := (P.beta_mem j.succ).2
      rw [hb] at h2; omega
    have ha₂ : P.alpha (nextIdx j) = σ₂.disjSum τ₂ := congrArg Prod.fst hp₂
    have hb₂ : P.beta (nextIdx j).succ = σ₂'.disjSum τ₂ := congrArg Prod.snd hp₂
    have hsub_lr : σ₂ ⊆ σ' ∧ τ₂ ⊆ τ₀ := by
      have h := ha₂ ▸ hfac.subset
      simpa only [Finset.disjSum_subset, Finset.toLeft_disjSum, Finset.toRight_disjSum] using h
    have hcard_lr : σ₂.card + τ₂.card + 1 = σ'.card + τ₀.card := by
      rw [ha₂, Finset.card_disjSum, Finset.card_disjSum] at hcard; exact hcard
    have hlc_le := Finset.card_le_card hsub_lr.1
    have hrc_le := Finset.card_le_card hsub_lr.2
    rcases Nat.eq_or_lt_of_le hrc_le with hrc_eq | hrc_lt
    · have hτeq : τ₂ = τ₀ := Finset.eq_of_subset_of_card_le hsub_lr.2 (by omega)
      subst hτeq
      have hσ₂_ssub : σ₂ ⊂ σ' :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_lr.1, fun h ↦ by subst h; omega⟩
      exact ⟨σ₂, σ₂', hσ₂ne, hσ₂VK, ha₂, hb₂, hσ₂_ssub⟩
    · exfalso
      have hσeq : σ₂ = σ' := Finset.eq_of_subset_of_card_le hsub_lr.1 (by omega)
      subst hσeq
      have hmem_prev : (σ.disjSum τ₂, σ₂.disjSum τ₂) ∈ pairsSet :=
        mem_joinPairSet_iff.mpr (Or.inr (Or.inr (Or.inl (mem_joinW₃_iff.mpr
          ⟨σ, σ₂, τ₂, hσne, hσVK, hτ₂L, hτ₂δ₁, rfl⟩))))
      exact (hpartner hmem_prev).2.2.1 _ (show (_, P.beta (nextIdx j).succ) ∈ pairsSet from
        ha₂ ▸ (mem_joinVectorField_pairs_iff _ _ _ _ _ _).mp (P.paired (nextIdx j)))
  have hseqK : ∀ k : ℕ, ∃ (σ σ' : Finset α), σ.Nonempty ∧ (σ, σ') ∈ VK.pairs ∧
      P.alpha (shiftIdx i₀ k) = σ.disjSum τ₀ ∧ P.beta (shiftIdx i₀ k).succ = σ'.disjSum τ₀ := by
    intro k
    induction k with
    | zero => rw [hshift_zero]; exact ⟨σ₀, σ₀', hσ₀ne, hσ₀VK, ha₀, hb₀⟩
    | succ k ih =>
      obtain ⟨σ, σ', hσne, hσVK, hak, hbk⟩ := ih; rw [hshift_succ]
      obtain ⟨σ₂, σ₂', hσ₂ne, hσ₂VK, ha₂, hb₂, _⟩ :=
        hstep_W₃ (shiftIdx i₀ k) hσne hσVK hak hbk
      exact ⟨σ₂, σ₂', hσ₂ne, hσ₂VK, ha₂, hb₂⟩
  refine join_proj_closed_contra hVKgrad P hpos hclosed (fun ω : Finset (α ⊕ β) ↦ ω.toLeft)
    i₀ (Finset.card_pos.mpr hσ₀ne) (fun m ↦ ?_) (fun m ↦ ?_) (fun k ↦ ?_)
  · obtain ⟨_, σ', _, hσVK, _, hbm⟩ := hseqK m.1
    have h0 := VK.card_add_one_of_mem hσ₀VK; have hm := VK.card_add_one_of_mem hσVK
    have hlen_eq : (σ₀'.disjSum τ₀).card = (σ'.disjSum τ₀).card := by
      rw [← hb₀, ← hbm, (P.beta_mem i₀.succ).2, (P.beta_mem (shiftIdx i₀ m.1).succ).2]
    rw [Finset.card_disjSum, Finset.card_disjSum] at hlen_eq
    rw [hbm, Finset.toLeft_disjSum]; omega
  · obtain ⟨σ, _, _, hσVK, ham, _⟩ := hseqK (m.1 + 1)
    have hlen_eq : (σ₀.disjSum τ₀).card = (σ.disjSum τ₀).card := by
      rw [← ha₀, ← ham, (P.alpha_mem i₀).2, (P.alpha_mem (shiftIdx i₀ (m.1 + 1))).2]
    rw [Finset.card_disjSum, Finset.card_disjSum] at hlen_eq
    rw [ham, Finset.toLeft_disjSum]; omega
  · obtain ⟨σ, σ', hσne, hσVK, hak, hbk⟩ := hseqK k
    obtain ⟨σ₂, _, _, _, ha₂, _, hssub⟩ := hstep_W₃ (shiftIdx i₀ k) hσne hσVK hak hbk
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · rw [hak, hbk, Finset.toLeft_disjSum, Finset.toLeft_disjSum]; exact hσVK
    · change (P.alpha (shiftIdx i₀ (k + 1))).toLeft ⊂ (P.beta (shiftIdx i₀ k).succ).toLeft
      rw [hshift_succ, ha₂, hbk, Finset.toLeft_disjSum, Finset.toLeft_disjSum]; exact hssub
    · obtain ⟨_, σ₂', _, _, _, hbk2⟩ := hseqK (k + 1)
      rw [hbk, hbk2, Finset.toLeft_disjSum, Finset.toLeft_disjSum] at heq
      rw [hbk, hbk2, heq]

/-- **Proposition `p4.12`**: the simplicial join of a combinatorial `d₁`-sphere `K` and a
combinatorial `d₂`-sphere `L` is a combinatorial `(d₁ + d₂ + 1)`-sphere. -/
theorem IsFormanSphere.join {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    (hK : IsFormanSphere K d₁) (hL : IsFormanSphere L d₂) :
    IsFormanSphere (K.join L) (d₁ + d₂ + 1) := by
  classical
  have h0K : d₁ = 0 → ∃ u v : α, u ≠ v ∧ K.faces = {{u}, {v}} := by
    rintro rfl
    obtain ⟨v₁, v₂, hv₁, hv₂, hne, hfaces⟩ := hK.card_zero_simplices_eq_two
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hv₁
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hv₂
    exact ⟨u, w, fun h ↦ hne (congrArg singleton h), hfaces⟩
  have h0L : d₂ = 0 → ∃ u v : β, u ≠ v ∧ L.faces = {{u}, {v}} := by
    rintro rfl
    obtain ⟨v₁, v₂, hv₁, hv₂, hne, hfaces⟩ := hL.card_zero_simplices_eq_two
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hv₁
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hv₂
    exact ⟨u, w, fun h ↦ hne (congrArg singleton h), hfaces⟩
  have hpm : (K.join L).IsPseudomanifold (d₁ + d₂ + 1) :=
    IsPseudomanifold.join hK.isPseudomanifold hL.isPseudomanifold
      hK.nonempty_realizationCell hL.nonempty_realizationCell h0K h0L
  have hcl : (K.join L).IsClosedWeakPseudomanifold (d₁ + d₂ + 1) :=
    IsClosedWeakPseudomanifold.join hK.isClosedWeakPseudomanifold hL.isClosedWeakPseudomanifold
      hK.nonempty_realizationCell hL.nonempty_realizationCell h0K h0L
  have hfin : (K.join L).faces.Finite := by
    let emb : Finset α × Finset β ↪ Finset (α ⊕ β) :=
      ⟨fun p ↦ p.1.disjSum p.2, fun _ _ h ↦
        Prod.ext (Finset.disjSum_inj.mp h).1 (Finset.disjSum_inj.mp h).2⟩
    refine ((hK.finite_faces.insert ∅).prod (hL.finite_faces.insert ∅)).image emb |>.subset ?_
    intro ω hω
    obtain ⟨_, hl, hr⟩ := AbstractSimplicialComplex.mem_join_iff.mp hω
    refine ⟨(ω.toLeft, ω.toRight), ⟨?_, ?_⟩, Finset.toLeft_disjSum_toRight⟩
    · rcases hl with hl0 | hlK; · exact Or.inl hl0
      · exact Or.inr hlK
    · rcases hr with hr0 | hrL; · exact Or.inl hr0
      · exact Or.inr hrL
  obtain ⟨_, _, _, VK, hVKgrad, γ₁, γ₂, hγ₁c, hγ₂c, hγne, hVKcrit⟩ := isFormanSphere_iff.mp hK
  obtain ⟨_, _, _, VL, hVLgrad, δ₁, δ₂, hδ₁c, hδ₂c, hδne, hVLcrit⟩ := isFormanSphere_iff.mp hL
  have hγ₂_ne_empty : γ₂ ≠ ∅ := (Finset.card_ne_zero.mp (by omega)).ne_empty
  have hδ₂_ne_empty : δ₂ ≠ ∅ := (Finset.card_ne_zero.mp (by omega)).ne_empty
  let W := joinVectorField VK VL hγ₁c hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit
  have hWgrad : W.IsGradient :=
    joinVectorField_isGradient hVKgrad hVLgrad hγ₁c hγ₂_ne_empty hγne hδ₁c hδ₂_ne_empty hδne
      hVKcrit hVLcrit
  have hWcrit : ∀ ω, W.IsCritical ω ↔
      ω = (∅ : Finset α).disjSum δ₁ ∨ ω = γ₂.disjSum δ₂ :=
    joinVectorField_isCritical_iff hγ₁c hγ₂_ne_empty hγne hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit
  rw [isFormanSphere_iff]
  refine ⟨hpm, hcl, hfin, W, hWgrad, (∅ : Finset α).disjSum δ₁, γ₂.disjSum δ₂,
    by simp [hδ₁c], by rw [Finset.card_disjSum, hγ₂c, hδ₂c]; omega,
    fun heq ↦ hγ₂_ne_empty (Finset.disjSum_inj.mp heq).1.symm, hWcrit⟩

end FormanSphereJoin

/-! ### 2. `ℤ_p`-Combinatorial Spheres and Finite Iterated Joins (`multiJoin`) -/

section MultiJoin

universe u

/-- The simplicial join of a `ℤ_p`-combinatorial `d₁`-sphere `K` and a `ℤ_p`-combinatorial
`d₂`-sphere `L` is a `ℤ_p`-combinatorial `(d₁ + d₂ + 1)`-sphere. -/
theorem IsZpCombinatorialSphere.join {α β : Type*} {p : ℕ}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {d₁ d₂ : ℕ}
    [MulAction (Multiplicative (ZMod p)) α] [MulAction (Multiplicative (ZMod p)) β]
    (hK : IsZpCombinatorialSphere p K d₁) (hL : IsZpCombinatorialSphere p L d₂) :
    IsZpCombinatorialSphere p (K.join L) (d₁ + d₂ + 1) := by
  rw [isZpCombinatorialSphere_iff] at hK hL ⊢
  obtain ⟨hp, hKact, hKtriv, hKsph⟩ := hK
  obtain ⟨_, hLact, hLtriv, hLsph⟩ := hL
  refine ⟨hp, ?_, hKtriv.join hLtriv, hKsph.join hLsph⟩
  exact IsSimplicialAction.join (K := K) (L := L) (Multiplicative (ZMod p))

/-- Vertex type of the `(n + 1)`-fold iterated simplicial join indexed by `Fin (n + 1)`. -/
@[expose] def multiJoinVertex : ∀ {n : ℕ}, (Fin (n + 1) → Type u) → Type u
  | 0, ι => ι 0
  | _ + 1, ι => multiJoinVertex (fun i ↦ ι i.castSucc) ⊕ ι (Fin.last _)

/-- Finite `(n + 1)`-fold iterated simplicial join of a family of complexes over `Fin (n + 1)`. -/
@[expose] def multiJoin : ∀ {n : ℕ} {ι : Fin (n + 1) → Type u},
    (∀ i, AbstractSimplicialComplex (ι i)) → AbstractSimplicialComplex (multiJoinVertex ι)
  | 0, _, S => S 0
  | _ + 1, _, S =>
    (multiJoin (fun i ↦ S i.castSucc)).join (S (Fin.last _))

/-- Explicit linear order on `multiJoinVertex ι` induced by linear orders on each factor (plain
`def`, not a global instance). -/
@[expose, instance_reducible]
def multiJoinLinearOrder : ∀ {n : ℕ} {ι : Fin (n + 1) → Type u},
    (∀ i, LinearOrder (ι i)) → LinearOrder (multiJoinVertex ι)
  | 0, _, h => h 0
  | _ + 1, _, h =>
    sumLinearOrder (multiJoinLinearOrder (fun i ↦ h i.castSucc)) (h (Fin.last _))

/-- Diagonal left `G`-action on `multiJoinVertex ι` induced by left `G`-actions on each
factor. -/
@[expose, instance_reducible]
def multiJoinMulAction (G : Type*) [Group G] : ∀ {n : ℕ} {ι : Fin (n + 1) → Type u},
    (∀ i, MulAction G (ι i)) → MulAction G (multiJoinVertex ι)
  | 0, _, h => h 0
  | _ + 1, _, h =>
    @Sum.instMulAction G _ _ _
      (multiJoinMulAction G (fun i ↦ h i.castSucc))
      (h (Fin.last _))

/-- Iterated joins preserve simplicial group actions. -/
theorem multiJoin_isSimplicialAction (G : Type*) [Group G] {n : ℕ} :
    ∀ {ι : Fin (n + 1) → Type u} {S : ∀ i, AbstractSimplicialComplex (ι i)}
      (hact : ∀ i, MulAction G (ι i)),
      (∀ i, @AbstractSimplicialComplex.IsSimplicialAction (ι i) (S i) G _ (hact i)) →
      @AbstractSimplicialComplex.IsSimplicialAction
        (multiJoinVertex ι) (multiJoin S) G _ (multiJoinMulAction G hact) := by
  induction n with
  | zero =>
    intro ι S hact hsimp
    exact hsimp 0
  | succ n ih =>
    intro ι S hact hsimp
    exact @IsSimplicialAction.join _ _
      (multiJoin (fun i ↦ S i.castSucc)) (S (Fin.last _)) G _
      (multiJoinMulAction G (fun i ↦ hact i.castSucc)) (hact (Fin.last _))
      (ih (fun i ↦ hact i.castSucc) (fun i ↦ hsimp i.castSucc))
      (hsimp (Fin.last _))

/-- Iterated joins preserve trivial simplex stabilizers. -/
theorem multiJoin_hasTrivialSimplexStabilizers (G : Type*) [Group G] {n : ℕ} :
    ∀ {ι : Fin (n + 1) → Type u} {S : ∀ i, AbstractSimplicialComplex (ι i)}
      (hact : ∀ i, MulAction G (ι i)),
      (∀ i, @HasTrivialSimplexStabilizers (ι i) (S i) G _ (hact i)) →
      @HasTrivialSimplexStabilizers
        (multiJoinVertex ι) (multiJoin S) G _ (multiJoinMulAction G hact) := by
  induction n with
  | zero =>
    intro ι S hact htriv
    exact htriv 0
  | succ n ih =>
    intro ι S hact htriv
    exact @HasTrivialSimplexStabilizers.join _ _
      (multiJoin (fun i ↦ S i.castSucc)) (S (Fin.last _)) G _
      (multiJoinMulAction G (fun i ↦ hact i.castSucc)) (hact (Fin.last _))
      (ih (fun i ↦ hact i.castSucc) (fun i ↦ htriv i.castSucc))
      (htriv (Fin.last _))

/-- Finite iterated join of combinatorial spheres `S_i` of dimensions `d_i` (`i : Fin (n + 1)`) is
a combinatorial sphere of dimension `∑ i, d_i + n`. -/
theorem multiJoin_isFormanSphere :
    ∀ {n : ℕ} {ι : Fin (n + 1) → Type u}
      {S : ∀ i, AbstractSimplicialComplex (ι i)} {d : Fin (n + 1) → ℕ},
      (∀ i, IsFormanSphere (S i) (d i)) →
      IsFormanSphere (multiJoin S) (∑ i, d i + n)
  | 0, _, _, _, hS => by
    rw [Fin.sum_univ_one, Nat.add_zero]
    exact hS 0
  | n + 1, _, S, d, hS => by
    have ih := multiJoin_isFormanSphere
      (S := fun i : Fin (n + 1) ↦ S i.castSucc) (d := fun i ↦ d i.castSucc)
      (fun i ↦ hS i.castSucc)
    have hjoin := ih.join (hS (Fin.last (n + 1)))
    have hdim : (∑ i : Fin (n + 1), d i.castSucc) + n + d (Fin.last (n + 1)) + 1 =
        (∑ i : Fin (n + 2), d i) + (n + 1) := by
      conv_rhs => rw [Fin.sum_univ_castSucc]
      omega
    rwa [hdim] at hjoin

/-- Finite iterated join of `ℤ_p`-combinatorial spheres `S_i` of dimensions `d_i`
(`i : Fin (n + 1)`) is a `ℤ_p`-combinatorial sphere of dimension `∑ i, d_i + n`. -/
theorem multiJoin_isZpCombinatorialSphere (p : ℕ) :
    ∀ {n : ℕ} {ι : Fin (n + 1) → Type u}
      {S : ∀ i, AbstractSimplicialComplex (ι i)} {d : Fin (n + 1) → ℕ},
      (hact : ∀ i, MulAction (Multiplicative (ZMod p)) (ι i)) →
      (∀ i, @IsZpCombinatorialSphere (ι i) p (S i) (d i) (hact i)) →
      @IsZpCombinatorialSphere (multiJoinVertex ι) p (multiJoin S) (∑ i, d i + n)
        (multiJoinMulAction (Multiplicative (ZMod p)) hact)
  | 0, _, _, _, _, hS => by
    rw [Fin.sum_univ_one, Nat.add_zero]
    exact hS 0
  | n + 1, _, S, d, hact, hS => by
    let _ : MulAction (Multiplicative (ZMod p)) (multiJoinVertex (fun i : Fin (n + 1) ↦ _)) :=
      multiJoinMulAction (Multiplicative (ZMod p)) (fun i ↦ hact i.castSucc)
    let _ : MulAction (Multiplicative (ZMod p)) _ := hact (Fin.last (n + 1))
    have ih := multiJoin_isZpCombinatorialSphere p
      (S := fun i : Fin (n + 1) ↦ S i.castSucc) (d := fun i ↦ d i.castSucc)
      (fun i ↦ hact i.castSucc) (fun i ↦ hS i.castSucc)
    have hjoin := ih.join (hS (Fin.last (n + 1)))
    have hdim : (∑ i : Fin (n + 1), d i.castSucc) + n + d (Fin.last (n + 1)) + 1 =
        (∑ i : Fin (n + 2), d i) + (n + 1) := by
      conv_rhs => rw [Fin.sum_univ_castSucc]
      omega
    rwa [hdim] at hjoin

end MultiJoin

end Papers.arxiv_2511_10319
