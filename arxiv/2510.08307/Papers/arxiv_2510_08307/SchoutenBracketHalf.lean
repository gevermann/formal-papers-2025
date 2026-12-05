module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.LieDerivative

/-!
# Unshuffle Half-Bracket and Block-Swap Combinatorics for the Schouten–Nijenhuis Bracket

Auxiliary balanced unshuffle contraction sums `SmoothMultivector.halfSchouten` and
`SmoothMultivector.halfSchoutenExtra`, their alternating and Leibniz properties, and the block-swap
permutation sign identity used to assemble the Schouten–Nijenhuis bracket in
`Papers.«arxiv-2510.08307».SchoutenBracket`.

## Main declarations

- `Papers.«arxiv-2510.08307».SmoothMultivector.unshuffleCompl`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.unshufflePerm`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.halfSchoutenSummand`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.halfSchouten`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.halfSchoutenExtra`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 2, `main.tex:173-206`).

## Formalization notes

None.
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

noncomputable section

namespace SmoothMultivector

section SchoutenHalf

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Complement of a `q`-subset inside `Fin (p + q + 1)`, as a `(p + 1)`-subset. -/
@[expose] def unshuffleCompl {p q : ℕ} (s : Set.powersetCard (Fin (p + q + 1)) q) :
    Set.powersetCard (Fin (p + q + 1)) (p + 1) :=
  ⟨Finset.univ \ s.val, by
    change (Finset.univ \ s.val).card = p + 1
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, s.prop]
    omega⟩

theorem unshuffleCompl_def {p q : ℕ} (s : Set.powersetCard (Fin (p + q + 1)) q) :
    unshuffleCompl s = ⟨Finset.univ \ s.val, by
      change (Finset.univ \ s.val).card = p + 1
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, s.prop]
      omega⟩ := rfl

lemma disjoint_unshuffleCompl {p q : ℕ} (s : Set.powersetCard (Fin (p + q + 1)) q) :
    Disjoint (unshuffleCompl s).val s.val :=
  Finset.sdiff_disjoint

/-- Unshuffle permutation on `Fin ((p + 1) + q)` placing `unshuffleCompl s` before `s`. -/
def unshufflePerm {p q : ℕ} (s : Set.powersetCard (Fin (p + q + 1)) q) :
    Equiv.Perm (Fin ((p + 1) + q)) :=
  Set.powersetCard.permOfDisjoint (disjoint_unshuffleCompl s)

private lemma orderEmb_fin_eq_id {N : ℕ} (g : Fin N ↪o Fin N) (x : Fin N) : g x = x := by
  apply Fin.ext
  apply le_antisymm
  · suffices h : ∀ d (k : Fin N), N - 1 - k.1 = d → (g k).1 ≤ k.1 from h (N - 1 - x.1) x rfl
    intro d
    induction d with
    | zero =>
      intro k hk
      have hk_bound : k.1 < N := k.2
      have hgk : (g k).1 < N := (g k).2
      omega
    | succ d ih =>
      intro k hk
      have hk_lt : k.1 + 1 < N := by
        have := k.2
        omega
      let k' : Fin N := ⟨k.1 + 1, hk_lt⟩
      have hkk' : k < k' := Nat.lt_succ_self k.1
      have hlt : (g k).1 < (g k').1 := g.lt_iff_lt.mpr hkk'
      have hle : (g k').1 ≤ k.1 + 1 := ih k' (by dsimp [k']; omega)
      omega
  · suffices h : ∀ n (k : Fin N), k.1 = n → k.1 ≤ (g k).1 from h x.1 x rfl
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      let k' : Fin N := ⟨n, by have := k.2; omega⟩
      have hk'k : k' < k := by
        change k'.1 < k.1
        dsimp [k']
        omega
      have hlt : (g k').1 < (g k).1 := g.lt_iff_lt.mpr hk'k
      have hle : n ≤ (g k').1 := ih k' rfl
      omega

lemma unshufflePerm_apply {p q : ℕ} (s : Set.powersetCard (Fin (p + q + 1)) q)
    (y : Fin ((p + 1) + q)) :
    (unshufflePerm s y : ℕ) =
      Fin.addCases
        (fun i ↦ (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) i : ℕ))
        (fun j ↦ (Set.powersetCard.ofFinEmbEquiv.symm s j : ℕ)) y := by
  have h1 := Set.powersetCard.orderEmbOfFin_permOfDisjoint
    (unshuffleCompl s) s (disjoint_unshuffleCompl s) y
  have hd_id : ∀ z : Fin ((p + 1) + q),
      ((Set.powersetCard.disjUnion (disjoint_unshuffleCompl s)).val.orderEmbOfFin
        (Set.powersetCard.disjUnion (disjoint_unshuffleCompl s)).prop z : ℕ) = (z : ℕ) := by
    intro z
    let g : Fin ((p + 1) + q) ↪o Fin ((p + 1) + q) :=
      ((Set.powersetCard.disjUnion (disjoint_unshuffleCompl s)).val.orderEmbOfFin
        (Set.powersetCard.disjUnion (disjoint_unshuffleCompl s)).prop).trans
        (Fin.castOrderIso (by omega : p + q + 1 = (p + 1) + q)).toOrderEmbedding
    exact congrArg Fin.val (orderEmb_fin_eq_id g z)
  dsimp only [unshufflePerm]
  rw [← hd_id _, h1]
  cases y using Fin.addCases with
  | left i =>
    simp [Fin.addCases_left, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  | right j =>
    simp [Fin.addCases_right, Set.powersetCard.ofFinEmbEquiv_symm_apply]

private lemma bracket_eq_zero_of_eq {m : ℕ} (𝒩 : SmoothMultivector I M m)
    (f : Fin m → C^∞⟮I, M; ℝ⟯) {i j : Fin m} (hij : i ≠ j) (hf : f i = f j) :
    𝒩.bracket f = 0 := by
  have hswap : f ∘ Equiv.swap i j = f := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [hf]
    · by_cases hkj : k = j
      · subst hkj; simp [hf]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hp := 𝒩.bracket_comp_perm f (Equiv.swap i j)
  rw [hswap, Equiv.Perm.sign_swap hij] at hp
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul] at hp
  ext x
  have hx := DFunLike.congr_fun hp x
  simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, Pi.neg_apply, Pi.zero_apply] at hx ⊢
  linarith

/-- Single unshuffle summand of `halfSchouten`. -/
@[expose] def halfSchoutenSummand {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    (s : Set.powersetCard (Fin (p + q + 1)) q) : C^∞⟮I, M; ℝ⟯ :=
  (Equiv.Perm.sign (unshufflePerm s) : ℝ) •
    Q.bracket (Fin.cons
      (P.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)))
      (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s))

theorem halfSchoutenSummand_def {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    (s : Set.powersetCard (Fin (p + q + 1)) q) :
    halfSchoutenSummand P Q f s =
      (Equiv.Perm.sign (unshufflePerm s) : ℝ) •
        Q.bracket (Fin.cons
          (P.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)))
          (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) := rfl

/-- Half-bracket contraction sum defining the Schouten–Nijenhuis bracket. -/
@[expose] def halfSchouten {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ∑ s : Set.powersetCard (Fin (p + q + 1)) q, halfSchoutenSummand P Q f s

theorem halfSchouten_def {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) :
    halfSchouten P Q f =
      ∑ s : Set.powersetCard (Fin (p + q + 1)) q, halfSchoutenSummand P Q f s := rfl

private def swapPowersetCard {N q : ℕ} (a b : Fin N) (s : Set.powersetCard (Fin N) q) :
    Set.powersetCard (Fin N) q :=
  ⟨s.val.map (Equiv.swap a b).toEmbedding, by
    change (s.val.map (Equiv.swap a b).toEmbedding).card = q
    rw [Finset.card_map, s.prop]⟩

private lemma swapPowersetCard_involutive {N q : ℕ} (a b : Fin N) :
    Function.Involutive (swapPowersetCard a b : Set.powersetCard (Fin N) q → _) := by
  intro s
  apply Subtype.ext
  ext x
  simp [swapPowersetCard]

private lemma halfSchoutenSummand_eq_zero_of_mem_mem {p q : ℕ}
    (P : SmoothMultivector I M (p + 1)) (Q : SmoothMultivector I M (q + 1))
    (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    {a b : Fin (p + q + 1)} (hab : a ≠ b) (hf : f a = f b)
    {s : Set.powersetCard (Fin (p + q + 1)) q} (ha : a ∈ s.val) (hb : b ∈ s.val) :
    halfSchoutenSummand P Q f s = 0 := by
  obtain ⟨i₀, hi₀⟩ := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s a |>.mpr ha
  obtain ⟨j₀, hj₀⟩ := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s b |>.mpr hb
  have hij : i₀.succ ≠ j₀.succ := fun h ↦ hab (hi₀ ▸ hj₀ ▸ congrArg _ (Fin.succ_injective _ h))
  have hfg :
      (Fin.cons (P.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)))
        (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s) : Fin (q + 1) → C^∞⟮I, M; ℝ⟯) i₀.succ =
      (Fin.cons (P.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)))
        (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s) : Fin (q + 1) → C^∞⟮I, M; ℝ⟯) j₀.succ := by
    simp [hi₀, hj₀, hf]
  simp only [halfSchoutenSummand, bracket_eq_zero_of_eq Q _ hij hfg, smul_zero]

private lemma halfSchoutenSummand_eq_zero_of_notMem_notMem {p q : ℕ}
    (P : SmoothMultivector I M (p + 1)) (Q : SmoothMultivector I M (q + 1))
    (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    {a b : Fin (p + q + 1)} (hab : a ≠ b) (hf : f a = f b)
    {s : Set.powersetCard (Fin (p + q + 1)) q} (ha : a ∉ s.val) (hb : b ∉ s.val) :
    halfSchoutenSummand P Q f s = 0 := by
  have hac : a ∈ (unshuffleCompl s).val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
  have hbc : b ∈ (unshuffleCompl s).val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
  obtain ⟨i₀, hi₀⟩ :=
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (unshuffleCompl s) a |>.mpr hac
  obtain ⟨j₀, hj₀⟩ :=
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (unshuffleCompl s) b |>.mpr hbc
  have hij : i₀ ≠ j₀ := fun h ↦ hab (hi₀ ▸ hj₀ ▸ congrArg _ h)
  have hfg : (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) i₀ =
      (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) j₀ := by
    simp [hi₀, hj₀, hf]
  have h0 : P.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) = 0 :=
    bracket_eq_zero_of_eq P _ hij hfg
  have hQ0 :
      Q.bracket (Fin.cons (0 : C^∞⟮I, M; ℝ⟯) (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) = 0 := by
    have hu := Q.bracket_update_smul
      (Fin.cons (0 : C^∞⟮I, M; ℝ⟯) (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) 0 (0 : ℝ) 0
    simpa only [Fin.update_cons_zero, zero_smul] using hu
  simp only [halfSchoutenSummand, h0, hQ0, smul_zero]

private lemma bracket_cons_comp_perm {q : ℕ} (Q : SmoothMultivector I M (q + 1))
    (h : C^∞⟮I, M; ℝ⟯) (g : Fin q → C^∞⟮I, M; ℝ⟯) (σ : Equiv.Perm (Fin q)) :
    Q.bracket (Fin.cons h (g ∘ σ)) =
      (Equiv.Perm.sign σ : ℝ) • Q.bracket (Fin.cons h g) := by
  let e : Fin 1 ⊕ Fin q ≃ Fin (q + 1) :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + q = q + 1))
  let σ' : Equiv.Perm (Fin (q + 1)) :=
    e.permCongr ((Equiv.refl (Fin 1)).sumCongr σ)
  have hcons : Fin.cons h (g ∘ σ) = (Fin.cons h g) ∘ σ' := by
    ext i
    cases i using Fin.cases with
    | zero =>
      have h0 : e (Sum.inl 0) = 0 := rfl
      have h0' : σ' 0 = 0 := by
        rw [← h0, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rfl
      simp [h0']
    | succ j =>
      have hj : ∀ r : Fin q, e (Sum.inr r) = r.succ := fun r ↦ by
        ext; simp [e]
      have hj' : σ' j.succ = (σ j).succ := by
        rw [← hj j, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        simp [hj]
      simp [hj']
  have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
    simp [σ', Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  rw [hcons, Q.bracket_comp_perm, hsign]

private lemma halfSchoutenSummand_swap_pair {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    {a b : Fin (p + q + 1)} (hab : a ≠ b) (hf : f a = f b)
    (s : Set.powersetCard (Fin (p + q + 1)) q) :
    halfSchoutenSummand P Q f (swapPowersetCard a b s) = -halfSchoutenSummand P Q f s := by
  let τ : Equiv.Perm (Fin (p + q + 1)) := Equiv.swap a b
  let s' := swapPowersetCard a b s
  have hfτ : f ∘ τ = f := by
    ext k
    by_cases hka : k = a
    · subst hka; simp [τ, hf]
    · by_cases hkb : k = b
      · subst hkb; simp [τ, hf]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hka hkb]
  have hmem_s : ∀ j : Fin q,
      τ (Set.powersetCard.ofFinEmbEquiv.symm s j) ∈ s'.val := by
    intro j
    exact Finset.mem_map.mpr
      ⟨_, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨j, rfl⟩, rfl⟩
  let σ_s : Equiv.Perm (Fin q) :=
    Equiv.ofBijective
      (fun j ↦ (Set.powersetCard.orderIsoOfFin s').symm
        ⟨τ (Set.powersetCard.ofFinEmbEquiv.symm s j), hmem_s j⟩)
      ⟨fun j₁ j₂ h ↦ by
        have h1 := congrArg Subtype.val ((Set.powersetCard.orderIsoOfFin s').symm.injective h)
        exact (Set.powersetCard.ofFinEmbEquiv.symm s).injective (τ.injective h1),
       fun k ↦ by
        have hk := (Set.powersetCard.orderIsoOfFin s' k).2
        dsimp only [s', swapPowersetCard] at hk
        obtain ⟨x, hx, hτx⟩ := Finset.mem_map.mp hk
        obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hx
        refine ⟨j, (Set.powersetCard.orderIsoOfFin s').injective (Subtype.ext ?_)⟩
        have h_eq : τ (Set.powersetCard.ofFinEmbEquiv.symm s j) =
            Set.powersetCard.ofFinEmbEquiv.symm s' k := by
          rw [hj]; exact hτx
        change ((Set.powersetCard.orderIsoOfFin s')
          ((Set.powersetCard.orderIsoOfFin s').symm _)).1 = _
        rw [(Set.powersetCard.orderIsoOfFin s').apply_symm_apply]
        exact h_eq⟩
  have hσs_eq : (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s') ∘ σ_s =
      f ∘ Set.powersetCard.ofFinEmbEquiv.symm s := by
    funext j
    have h1 : Set.powersetCard.ofFinEmbEquiv.symm s' (σ_s j) =
        τ (Set.powersetCard.ofFinEmbEquiv.symm s j) := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      exact congrArg Subtype.val ((Set.powersetCard.orderIsoOfFin s').apply_symm_apply _)
    simp only [Function.comp_apply, h1]
    exact congrFun hfτ _
  have hmem_c : ∀ i : Fin (p + 1),
      τ (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) i) ∈ (unshuffleCompl s').val := by
    intro i
    have hi : Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) i ∈ (unshuffleCompl s).val :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (unshuffleCompl s) _).mp ⟨i, rfl⟩
    rw [unshuffleCompl, Finset.mem_sdiff] at hi ⊢
    refine ⟨Finset.mem_univ _, fun hmem ↦ hi.2 ?_⟩
    dsimp only [s', swapPowersetCard] at hmem
    obtain ⟨x, hx, hτx⟩ := Finset.mem_map.mp hmem
    exact τ.injective hτx ▸ hx
  let σ_c : Equiv.Perm (Fin (p + 1)) :=
    Equiv.ofBijective
      (fun i ↦ (Set.powersetCard.orderIsoOfFin (unshuffleCompl s')).symm
        ⟨τ (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) i), hmem_c i⟩)
      ⟨fun i₁ i₂ h ↦ by
        have h1 := congrArg Subtype.val
          ((Set.powersetCard.orderIsoOfFin (unshuffleCompl s')).symm.injective h)
        exact (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)).injective (τ.injective h1),
       fun k ↦ by
        have hk := (Set.powersetCard.orderIsoOfFin (unshuffleCompl s') k).2
        rw [unshuffleCompl, Finset.mem_sdiff] at hk
        have hmem_c0 : τ.symm (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s') k) ∈
            (unshuffleCompl s).val := by
          rw [unshuffleCompl, Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun hmem ↦ hk.2 ?_⟩
          dsimp only [s', swapPowersetCard]
          exact Finset.mem_map.mpr ⟨_, hmem, τ.apply_symm_apply _⟩
        obtain ⟨i, hi⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (unshuffleCompl s) _).mpr hmem_c0
        refine ⟨i, (Set.powersetCard.orderIsoOfFin (unshuffleCompl s')).injective (Subtype.ext ?_)⟩
        have h_eq : τ (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) i) =
            Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s') k := by
          rw [hi]
          exact τ.apply_symm_apply _
        change ((Set.powersetCard.orderIsoOfFin (unshuffleCompl s'))
          ((Set.powersetCard.orderIsoOfFin (unshuffleCompl s')).symm _)).1 = _
        rw [(Set.powersetCard.orderIsoOfFin (unshuffleCompl s')).apply_symm_apply]
        exact h_eq⟩
  have hσc_eq : (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s')) ∘ σ_c =
      f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) := by
    funext i
    have h1 : Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s') (σ_c i) =
        τ (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) i) := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      exact congrArg Subtype.val
        ((Set.powersetCard.orderIsoOfFin (unshuffleCompl s')).apply_symm_apply _)
    simp only [Function.comp_apply, h1]
    exact congrFun hfτ _
  let τ' : Equiv.Perm (Fin ((p + 1) + q)) :=
    (finCongr (by omega : p + q + 1 = (p + 1) + q)).permCongr τ
  let σ_cs : Equiv.Perm (Fin ((p + 1) + q)) :=
    finSumFinEquiv.permCongr (σ_c.sumCongr σ_s)
  have hperm_rel : unshufflePerm s' * σ_cs = τ' * unshufflePerm s := by
    ext y
    cases y using Fin.addCases with
    | left i =>
      have hcs : σ_cs (Fin.castAdd q i) = Fin.castAdd q (σ_c i) := by
        have hfl : finSumFinEquiv (Sum.inl i) = Fin.castAdd q i := rfl
        rw [← hfl, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rfl
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hcs]
      rw [unshufflePerm_apply s' (Fin.castAdd q (σ_c i)), Fin.addCases_left,
        Set.powersetCard.ofFinEmbEquiv_symm_apply]
      have hsc : (unshuffleCompl s').val.orderEmbOfFin (unshuffleCompl s').prop (σ_c i) =
          τ (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) i) :=
        congrArg Subtype.val
          ((Set.powersetCard.orderIsoOfFin (unshuffleCompl s')).apply_symm_apply _)
      rw [hsc]
      have hy : (unshufflePerm s (Fin.castAdd q i) : ℕ) =
          (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) i : ℕ) := by
        rw [unshufflePerm_apply s (Fin.castAdd q i), Fin.addCases_left]
      have hy' : finCongr (by omega : (p + 1) + q = p + q + 1)
          (unshufflePerm s (Fin.castAdd q i)) =
          Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s) i := Fin.ext hy
      simp [τ', Equiv.permCongr_apply, hy']
    | right j =>
      have hcs : σ_cs (Fin.natAdd (p + 1) j) = Fin.natAdd (p + 1) (σ_s j) := by
        have hfr : finSumFinEquiv (Sum.inr j) = Fin.natAdd (p + 1) j := rfl
        rw [← hfr, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rfl
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hcs]
      rw [unshufflePerm_apply s' (Fin.natAdd (p + 1) (σ_s j)), Fin.addCases_right,
        Set.powersetCard.ofFinEmbEquiv_symm_apply]
      have hss : s'.val.orderEmbOfFin s'.prop (σ_s j) =
          τ (Set.powersetCard.ofFinEmbEquiv.symm s j) :=
        congrArg Subtype.val ((Set.powersetCard.orderIsoOfFin s').apply_symm_apply _)
      rw [hss]
      have hy : (unshufflePerm s (Fin.natAdd (p + 1) j) : ℕ) =
          (Set.powersetCard.ofFinEmbEquiv.symm s j : ℕ) := by
        rw [unshufflePerm_apply s (Fin.natAdd (p + 1) j), Fin.addCases_right]
      have hy' : finCongr (by omega : (p + 1) + q = p + q + 1)
          (unshufflePerm s (Fin.natAdd (p + 1) j)) =
          Set.powersetCard.ofFinEmbEquiv.symm s j := Fin.ext hy
      simp [τ', Equiv.permCongr_apply, hy']
  have hsign_rel :
      Equiv.Perm.sign (unshufflePerm s') * (Equiv.Perm.sign σ_c * Equiv.Perm.sign σ_s) =
        -Equiv.Perm.sign (unshufflePerm s) := by
    have h1 := congrArg Equiv.Perm.sign hperm_rel
    simp only [map_mul, σ_cs, τ', Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
      τ, Equiv.Perm.sign_swap hab, neg_one_mul] at h1
    exact h1
  have hσs_eq' : f ∘ Set.powersetCard.ofFinEmbEquiv.symm s' =
      (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s) ∘ σ_s.symm := by
    rw [← hσs_eq]; funext j; simp
  have hσc_eq' : f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s') =
      (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) ∘ σ_c.symm := by
    rw [← hσc_eq]; funext i; simp
  dsimp only [halfSchoutenSummand]
  have hcons : ∀ u,
      Fin.cons u ((f ∘ Set.powersetCard.ofFinEmbEquiv.symm s) ∘ σ_s.symm) =
      Function.update
        (Fin.cons (0 : C^∞⟮I, M; ℝ⟯) ((f ∘ Set.powersetCard.ofFinEmbEquiv.symm s) ∘ σ_s.symm) :
          Fin (q + 1) → C^∞⟮I, M; ℝ⟯)
        0 u := by
    intro u; ext k; cases k using Fin.cases <;> simp
  rw [hσs_eq', hσc_eq', P.bracket_comp_perm,
    hcons ((Equiv.Perm.sign σ_c.symm : ℝ) •
      P.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s))),
    Q.bracket_update_smul,
    ← hcons (P.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s))),
    bracket_cons_comp_perm, Equiv.Perm.sign_symm, Equiv.Perm.sign_symm, smul_smul, smul_smul,
    ← neg_smul]
  congr 1
  have h3 : (((Equiv.Perm.sign (unshufflePerm (swapPowersetCard a b s)) *
      (Equiv.Perm.sign σ_c * Equiv.Perm.sign σ_s) : ℤˣ) : ℝ)) =
      ((-Equiv.Perm.sign (unshufflePerm s) : ℤˣ) : ℝ) := by
    exact_mod_cast (hsign_rel :
      Equiv.Perm.sign (unshufflePerm (swapPowersetCard a b s)) *
        (Equiv.Perm.sign σ_c * Equiv.Perm.sign σ_s) =
      -Equiv.Perm.sign (unshufflePerm s))
  simpa [Units.val_mul, mul_assoc] using h3

lemma halfSchouten_eq_zero_of_eq {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    {a b : Fin (p + q + 1)} (hab : a ≠ b) (hf : f a = f b) :
    halfSchouten P Q f = 0 := by
  dsimp only [halfSchouten]
  let active : Finset (Set.powersetCard (Fin (p + q + 1)) q) :=
    Finset.univ.filter fun s ↦ (a ∈ s.val ∧ b ∉ s.val) ∨ (b ∈ s.val ∧ a ∉ s.val)
  have hsub : ∑ s ∈ Finset.univ \ active, halfSchoutenSummand P Q f s = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hnot : ¬ ((a ∈ s.val ∧ b ∉ s.val) ∨ (b ∈ s.val ∧ a ∉ s.val)) := by
      simpa [active] using (Finset.mem_sdiff.mp hs).2
    by_cases ha : a ∈ s.val
    · have hb : b ∈ s.val := by tauto
      exact halfSchoutenSummand_eq_zero_of_mem_mem P Q f hab hf ha hb
    · have hb : b ∉ s.val := by tauto
      exact halfSchoutenSummand_eq_zero_of_notMem_notMem P Q f hab hf ha hb
  rw [← Finset.sum_sdiff (Finset.subset_univ active), hsub, zero_add]
  refine Finset.sum_involution (fun s _ ↦ swapPowersetCard a b s)
    (fun s _ ↦ by rw [halfSchoutenSummand_swap_pair P Q f hab hf s, add_neg_cancel])
    (fun s hs _ hfix ↦ by
      have h1 : (swapPowersetCard a b s).val = s.val := congrArg Subtype.val hfix
      have hmem_iff : a ∈ s.val ↔ b ∈ s.val := by
        constructor
        · intro ha
          rw [← h1]
          exact Finset.mem_map.mpr ⟨a, ha, by simp⟩
        · intro hb
          rw [← h1]
          exact Finset.mem_map.mpr ⟨b, hb, by simp⟩
      have hact := (Finset.mem_filter.mp hs).2
      tauto)
    (fun s hs ↦ by
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have ha_iff : a ∈ (swapPowersetCard a b s).val ↔ b ∈ s.val := by
        simp only [swapPowersetCard, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, hxq⟩
          have : x = b := (Equiv.swap a b).injective (hxq.trans (Equiv.swap_apply_right a b).symm)
          rwa [← this]
        · intro hb; exact ⟨b, hb, Equiv.swap_apply_right a b⟩
      have hb_iff : b ∈ (swapPowersetCard a b s).val ↔ a ∈ s.val := by
        simp only [swapPowersetCard, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, hxq⟩
          have : x = a := (Equiv.swap a b).injective (hxq.trans (Equiv.swap_apply_left a b).symm)
          rwa [← this]
        · intro ha; exact ⟨a, ha, Equiv.swap_apply_left a b⟩
      tauto)
    (fun s _ ↦ swapPowersetCard_involutive a b s)

private lemma update_comp_of_notMem {N k : ℕ} {α : Type*} (f : Fin N → α) (i : Fin N) (u : α)
    (t : Set.powersetCard (Fin N) k) (hi : i ∉ t.val) :
    (Function.update f i u) ∘ Set.powersetCard.ofFinEmbEquiv.symm t =
      f ∘ Set.powersetCard.ofFinEmbEquiv.symm t := by
  ext r
  have hne : Set.powersetCard.ofFinEmbEquiv.symm t r ≠ i := fun h ↦
    hi (h ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨r, rfl⟩)
  simp [hne]

private lemma update_comp_of_mem {N k : ℕ} {α : Type*} (f : Fin N → α) (i : Fin N) (u : α)
    (t : Set.powersetCard (Fin N) k) (j₀ : Fin k)
    (hj₀ : Set.powersetCard.ofFinEmbEquiv.symm t j₀ = i) :
    (Function.update f i u) ∘ Set.powersetCard.ofFinEmbEquiv.symm t =
      Function.update (f ∘ Set.powersetCard.ofFinEmbEquiv.symm t) j₀ u := by
  ext r
  by_cases hr : r = j₀
  · subst hr; simp [hj₀]
  · have hne : Set.powersetCard.ofFinEmbEquiv.symm t r ≠ i := fun h ↦
      hr ((Set.powersetCard.ofFinEmbEquiv.symm t).injective (h.trans hj₀.symm))
    simp [hr, hne]

private lemma cons_eq_update_zero {q : ℕ} {α : Type*} [Zero α] (g : Fin q → α) (u : α) :
    Fin.cons u g = Function.update (Fin.cons (0 : α) g : Fin (q + 1) → α) 0 u := by
  ext k; cases k using Fin.cases <;> simp

lemma halfSchouten_update_add {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    (i : Fin (p + q + 1)) (g₁ g₂ : C^∞⟮I, M; ℝ⟯) :
    halfSchouten P Q (Function.update f i (g₁ + g₂)) =
      halfSchouten P Q (Function.update f i g₁) + halfSchouten P Q (Function.update f i g₂) := by
  dsimp only [halfSchouten]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [halfSchoutenSummand]
  by_cases hi : i ∈ s.val
  · obtain ⟨j₀, hj₀⟩ := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i |>.mpr hi
    have hic : i ∉ (unshuffleCompl s).val := by simp [unshuffleCompl, hi]
    rw [update_comp_of_notMem f i _ (unshuffleCompl s) hic,
      update_comp_of_notMem f i _ (unshuffleCompl s) hic,
      update_comp_of_notMem f i _ (unshuffleCompl s) hic,
      update_comp_of_mem f i _ s j₀ hj₀,
      update_comp_of_mem f i _ s j₀ hj₀,
      update_comp_of_mem f i _ s j₀ hj₀,
      Fin.cons_update, Fin.cons_update, Fin.cons_update,
      Q.bracket_update_add, smul_add]
  · have hic : i ∈ (unshuffleCompl s).val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    obtain ⟨j₀, hj₀⟩ := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (unshuffleCompl s) i |>.mpr hic
    rw [update_comp_of_notMem f i _ s hi,
      update_comp_of_notMem f i _ s hi,
      update_comp_of_notMem f i _ s hi,
      update_comp_of_mem f i _ (unshuffleCompl s) j₀ hj₀,
      update_comp_of_mem f i _ (unshuffleCompl s) j₀ hj₀,
      update_comp_of_mem f i _ (unshuffleCompl s) j₀ hj₀,
      P.bracket_update_add,
      cons_eq_update_zero _ (P.bracket _ + P.bracket _),
      cons_eq_update_zero _ (P.bracket _),
      cons_eq_update_zero _ (P.bracket _),
      Q.bracket_update_add, smul_add]

lemma halfSchouten_update_smul {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    (i : Fin (p + q + 1)) (c : ℝ) (g : C^∞⟮I, M; ℝ⟯) :
    halfSchouten P Q (Function.update f i (c • g)) =
      c • halfSchouten P Q (Function.update f i g) := by
  dsimp only [halfSchouten]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [halfSchoutenSummand]
  by_cases hi : i ∈ s.val
  · obtain ⟨j₀, hj₀⟩ := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i |>.mpr hi
    have hic : i ∉ (unshuffleCompl s).val := by simp [unshuffleCompl, hi]
    rw [update_comp_of_notMem f i _ (unshuffleCompl s) hic,
      update_comp_of_notMem f i _ (unshuffleCompl s) hic,
      update_comp_of_mem f i _ s j₀ hj₀,
      update_comp_of_mem f i _ s j₀ hj₀,
      Fin.cons_update, Fin.cons_update, Q.bracket_update_smul, smul_comm]
  · have hic : i ∈ (unshuffleCompl s).val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    obtain ⟨j₀, hj₀⟩ := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (unshuffleCompl s) i |>.mpr hic
    rw [update_comp_of_notMem f i _ s hi,
      update_comp_of_notMem f i _ s hi,
      update_comp_of_mem f i _ (unshuffleCompl s) j₀ hj₀,
      update_comp_of_mem f i _ (unshuffleCompl s) j₀ hj₀,
      P.bracket_update_smul,
      cons_eq_update_zero _ (c • P.bracket _),
      cons_eq_update_zero _ (P.bracket _),
      Q.bracket_update_smul, smul_comm]

/-- Complement-without-`i` bijection on `q`-subsets avoiding `i`. -/
@[expose] def complWithout {p q : ℕ} (i : Fin (p + q + 1))
    (s : {s : Set.powersetCard (Fin (p + q + 1)) q // i ∉ s.val}) :
    {t : Set.powersetCard (Fin (q + p + 1)) p //
      finCongr (by omega : p + q + 1 = q + p + 1) i ∉ t.val} :=
  ⟨⟨((Finset.univ \ s.1.val).erase i).map (finCongr (by omega : p + q + 1 = q + p + 1)).toEmbedding,
    by
      change (((Finset.univ \ s.1.val).erase i).map
        (finCongr (by omega : p + q + 1 = q + p + 1)).toEmbedding).card = p
      have hi : i ∈ Finset.univ \ s.1.val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, s.2⟩
      rw [Finset.card_map, Finset.card_erase_of_mem hi, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        s.1.prop]
      omega⟩, by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_erase, not_exists, not_and]
    intro x hx hxi
    have hxi' : x = i := (finCongr (by omega : p + q + 1 = q + p + 1)).injective hxi
    exact hx.1 hxi'⟩

theorem complWithout_def {p q : ℕ} (i : Fin (p + q + 1))
    (s : {s : Set.powersetCard (Fin (p + q + 1)) q // i ∉ s.val}) :
    complWithout i s =
      ⟨⟨((Finset.univ \ s.1.val).erase i).map
          (finCongr (by omega : p + q + 1 = q + p + 1)).toEmbedding,
        by
          change (((Finset.univ \ s.1.val).erase i).map
            (finCongr (by omega : p + q + 1 = q + p + 1)).toEmbedding).card = p
          have hi : i ∈ Finset.univ \ s.1.val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, s.2⟩
          rw [Finset.card_map, Finset.card_erase_of_mem hi, Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            s.1.prop]
          omega⟩, by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_erase, not_exists, not_and]
        intro x hx hxi
        have hxi' : x = i := (finCongr (by omega : p + q + 1 = q + p + 1)).injective hxi
        exact hx.1 hxi'⟩ := rfl

lemma complWithout_involutive_aux {p q : ℕ} (i : Fin (p + q + 1))
    (s : {s : Set.powersetCard (Fin (p + q + 1)) q // i ∉ s.val}) :
    (complWithout (finCongr (by omega : p + q + 1 = q + p + 1) i) (complWithout i s)).1.val =
      s.1.val := by
  ext x
  simp only [complWithout, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_erase,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨hyi, hnot⟩, hyx⟩
    subst hyx
    by_cases hxs : finCongr (by omega : q + p + 1 = p + q + 1) y ∈ s.1.val
    · exact hxs
    · exfalso
      apply hnot
      refine ⟨finCongr (by omega : q + p + 1 = p + q + 1) y, ⟨fun hxi ↦ hyi ?_, hxs⟩, ?_⟩
      · ext
        exact (congrArg Fin.val hxi).trans (by simp)
      · ext; rfl
  · intro hxs
    refine ⟨finCongr (by omega : p + q + 1 = q + p + 1) x, ⟨?_, ?_⟩, ?_⟩
    · intro h
      have hxi : x = i := (finCongr (by omega : p + q + 1 = q + p + 1)).injective h
      subst hxi
      exact s.2 hxs
    · rintro ⟨z, ⟨hzi, hzs⟩, hz⟩
      have hzx : z = x := (finCongr (by omega : p + q + 1 = q + p + 1)).injective hz
      subst hzx
      exact hzs hxs
    · ext; rfl

/-- Extra Leibniz cross-term arising when differentiating a product in slot `i`
of `halfSchouten`. -/
@[expose] def halfSchoutenExtra {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    (i : Fin (p + q + 1)) (g₁ g₂ : C^∞⟮I, M; ℝ⟯)
    (s : Set.powersetCard (Fin (p + q + 1)) q) : C^∞⟮I, M; ℝ⟯ :=
  if hi : i ∈ s.val then 0
  else
    let hic : i ∈ (unshuffleCompl s).val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    let j₀ : Fin (p + 1) :=
      Classical.choose ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        (unshuffleCompl s) i).mpr hic)
    (Equiv.Perm.sign (unshufflePerm s) : ℝ) •
      (P.bracket (Function.update
          (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) j₀ g₂) *
          Q.bracket (Fin.cons g₁ (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) +
        P.bracket (Function.update
          (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) j₀ g₁) *
          Q.bracket (Fin.cons g₂ (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)))

theorem halfSchoutenExtra_def {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    (i : Fin (p + q + 1)) (g₁ g₂ : C^∞⟮I, M; ℝ⟯)
    (s : Set.powersetCard (Fin (p + q + 1)) q) :
    halfSchoutenExtra P Q f i g₁ g₂ s =
      if hi : i ∈ s.val then 0
      else
        let hic : i ∈ (unshuffleCompl s).val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
        let j₀ : Fin (p + 1) :=
          Classical.choose ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
            (unshuffleCompl s) i).mpr hic)
        (Equiv.Perm.sign (unshufflePerm s) : ℝ) •
          (P.bracket (Function.update
              (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) j₀ g₂) *
              Q.bracket (Fin.cons g₁ (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) +
            P.bracket (Function.update
              (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) j₀ g₁) *
              Q.bracket (Fin.cons g₂ (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s))) := rfl

lemma halfSchouten_update_mul {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    (i : Fin (p + q + 1)) (g₁ g₂ : C^∞⟮I, M; ℝ⟯) :
    halfSchouten P Q (Function.update f i (g₁ * g₂)) =
      g₁ * halfSchouten P Q (Function.update f i g₂) +
      g₂ * halfSchouten P Q (Function.update f i g₁) +
      ∑ s : Set.powersetCard (Fin (p + q + 1)) q, halfSchoutenExtra P Q f i g₁ g₂ s := by
  dsimp only [halfSchouten]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hi : i ∈ s.val
  · simp only [halfSchoutenExtra, hi, ↓reduceDIte, add_zero]
    dsimp only [halfSchoutenSummand]
    obtain ⟨j₀, hj₀⟩ := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i |>.mpr hi
    have hic : i ∉ (unshuffleCompl s).val := by simp [unshuffleCompl, hi]
    rw [update_comp_of_notMem f i _ (unshuffleCompl s) hic,
      update_comp_of_notMem f i _ (unshuffleCompl s) hic,
      update_comp_of_notMem f i _ (unshuffleCompl s) hic,
      update_comp_of_mem f i _ s j₀ hj₀,
      update_comp_of_mem f i _ s j₀ hj₀,
      update_comp_of_mem f i _ s j₀ hj₀,
      Fin.cons_update, Fin.cons_update, Fin.cons_update, Q.bracket_update_mul]
    simp only [smul_add, mul_smul_comm]
  · simp only [halfSchoutenExtra, hi, ↓reduceDIte]
    dsimp only [halfSchoutenSummand]
    have hic : i ∈ (unshuffleCompl s).val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    have hj₀ : Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)
        (Classical.choose ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (unshuffleCompl s) i).mpr hic)) = i :=
      Classical.choose_spec ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        (unshuffleCompl s) i).mpr hic)
    set j₀ := Classical.choose ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (unshuffleCompl s) i).mpr hic)
    rw [update_comp_of_notMem f i _ s hi,
      update_comp_of_notMem f i _ s hi,
      update_comp_of_notMem f i _ s hi,
      update_comp_of_mem f i _ (unshuffleCompl s) j₀ hj₀,
      update_comp_of_mem f i _ (unshuffleCompl s) j₀ hj₀,
      update_comp_of_mem f i _ (unshuffleCompl s) j₀ hj₀,
      P.bracket_update_mul]
    have hQ_add : ∀ u v, Q.bracket (Fin.cons (u + v) (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) =
        Q.bracket (Fin.cons u (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) +
          Q.bracket (Fin.cons v (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) := fun u v ↦ by
      rw [cons_eq_update_zero _ (u + v), Q.bracket_update_add,
        ← cons_eq_update_zero _ u, ← cons_eq_update_zero _ v]
    have hQ_mul : ∀ u v, Q.bracket (Fin.cons (u * v) (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) =
        u * Q.bracket (Fin.cons v (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) +
          v * Q.bracket (Fin.cons u (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) := fun u v ↦ by
      rw [cons_eq_update_zero _ (u * v), Q.bracket_update_mul,
        ← cons_eq_update_zero _ u, ← cons_eq_update_zero _ v]
    rw [hQ_add, hQ_mul, hQ_mul]
    simp only [smul_add, mul_smul_comm]
    abel

/-- Block-swap permutation on `Fin (p + q)` exchanging `[0, p)` and `[p, p + q)`. -/
def blockSwap (p q : ℕ) : Equiv.Perm (Fin (p + q)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin p) (Fin q))).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm q p)))

@[simp]
lemma blockSwap_apply_val (p q : ℕ) (x : Fin (p + q)) :
    (blockSwap p q x : ℕ) = if x.1 < p then q + x.1 else x.1 - p := by
  cases x using Fin.addCases with
  | left a =>
    have ha : (Fin.castAdd q a : ℕ) < p := a.2
    simp [blockSwap, Nat.add_comm]
  | right b =>
    simp [blockSwap]

private lemma sign_blockSwap_one (q : ℕ) :
    Equiv.Perm.sign (blockSwap 1 q) = (-1 : ℤˣ) ^ q := by
  induction q with
  | zero =>
    have h1 : blockSwap 1 0 = 1 := by
      ext x; simp
    rw [h1, map_one, pow_zero]
  | succ q ih =>
    let e : Fin (1 + (q + 1)) ≃ Fin 1 ⊕ Fin (1 + q) :=
      (finCongr (by omega : 1 + (q + 1) = 1 + (1 + q))).trans finSumFinEquiv.symm
    let e' : Fin (1 + (q + 1)) ≃ (Fin 1 ⊕ Fin 1) ⊕ Fin q :=
      (((finCongr (by omega : 1 + (q + 1) = 1 + (1 + q))).trans finSumFinEquiv.symm).trans
        ((Equiv.refl (Fin 1)).sumCongr finSumFinEquiv.symm)).trans
        (Equiv.sumAssoc (Fin 1) (Fin 1) (Fin q)).symm
    let sw : Equiv.Perm ((Fin 1 ⊕ Fin 1) ⊕ Fin q) :=
      (Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))).sumCongr (Equiv.refl (Fin q))
    have hfact : blockSwap 1 (q + 1) =
        (e.symm.permCongr ((Equiv.refl (Fin 1)).sumCongr (blockSwap 1 q))) *
          (e'.symm.permCongr sw) := by
      ext x
      rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm,
        Equiv.permCongr_apply, Equiv.symm_symm, blockSwap_apply_val]
      dsimp only [sw]
      rcases x with ⟨_ | k, hk⟩
      · have hs0 : e'.symm (Sum.inl (Sum.inl 0)) = ⟨0, hk⟩ := by
          apply Fin.ext; simp [e']
        have hf0 : e' ⟨0, hk⟩ = Sum.inl (Sum.inl 0) := e'.eq_symm_apply.mp hs0.symm
        have hs1 : e'.symm (Sum.inl (Sum.inr 0)) = ⟨1, by omega⟩ := by
          apply Fin.ext; simp [e']
        have he1 : e ⟨1, by omega⟩ = Sum.inr ⟨0, by omega⟩ :=
          e.eq_symm_apply.mp (by
            apply Fin.ext
            simp [e, Nat.mod_eq_of_lt (by omega : 1 < 1 + (q + 1))])
        rw [hf0]
        simp only [Equiv.sumCongr_apply, Equiv.swap_apply_left, Equiv.coe_refl,
          Sum.map_inl, Sum.map_inr, hs1, he1]
        simp [e]
      · rcases k with _ | k'
        · have hs1 : e'.symm (Sum.inl (Sum.inr 0)) = ⟨1, hk⟩ := by
            apply Fin.ext; simp [e']
          have hf1 : e' ⟨1, hk⟩ = Sum.inl (Sum.inr 0) := e'.eq_symm_apply.mp hs1.symm
          have hs0 : e'.symm (Sum.inl (Sum.inl 0)) = ⟨0, by omega⟩ := by
            apply Fin.ext; simp [e']
          have he0 : e ⟨0, by omega⟩ = Sum.inl 0 :=
            e.eq_symm_apply.mp (by apply Fin.ext; simp [e])
          rw [hf1]
          simp only [Equiv.sumCongr_apply, Equiv.swap_apply_right, Equiv.coe_refl, id_eq,
            Sum.map_inl, hs0, he0]
          simp [e]
        · have hsk : e'.symm (Sum.inr ⟨k', by omega⟩) = ⟨k' + 2, hk⟩ := by
            apply Fin.ext; simp [e']; omega
          have hfk : e' ⟨k' + 2, hk⟩ = Sum.inr ⟨k', by omega⟩ :=
            e'.eq_symm_apply.mp hsk.symm
          have hek : e ⟨k' + 2, hk⟩ = Sum.inr ⟨k' + 1, by omega⟩ :=
            e.eq_symm_apply.mp (by apply Fin.ext; simp [e]; omega)
          rw [hfk]
          simp only [Equiv.sumCongr_apply, Equiv.coe_refl, id_eq, Sum.map_inr, hsk, hek]
          simp [e]
    rw [hfact, map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr,
      Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr,
      Equiv.Perm.sign_refl, Equiv.Perm.sign_refl,
      Equiv.Perm.sign_swap (by decide), ih, pow_succ]
    simp [mul_comm]

/-- Sign of the block-swap permutation on `Fin (p + q)` is `(-1)^{p q}`. -/
theorem sign_blockSwap (p q : ℕ) :
    Equiv.Perm.sign (blockSwap p q) = (-1 : ℤˣ) ^ (p * q) := by
  induction p with
  | zero =>
    have h1 : blockSwap 0 q = 1 := by
      ext x; simp
    rw [h1, map_one, Nat.zero_mul, pow_zero]
  | succ p ih =>
    let e₁ : Fin ((p + 1) + q) ≃ Fin (p + q) ⊕ Fin 1 :=
      (finCongr (by omega : (p + 1) + q = (p + q) + 1)).trans finSumFinEquiv.symm
    let e₂ : Fin ((p + 1) + q) ≃ Fin p ⊕ Fin (1 + q) :=
      (finCongr (by omega : (p + 1) + q = p + (1 + q))).trans finSumFinEquiv.symm
    have hfact : blockSwap (p + 1) q =
        (e₁.symm.permCongr ((blockSwap p q).sumCongr (Equiv.refl (Fin 1)))) *
          (e₂.symm.permCongr ((Equiv.refl (Fin p)).sumCongr (blockSwap 1 q))) := by
      ext x
      rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm,
        Equiv.permCongr_apply, Equiv.symm_symm, blockSwap_apply_val]
      by_cases hxp : x.1 < p
      · have hs2 : e₂.symm (Sum.inl ⟨x.1, hxp⟩) = x := by
          apply Fin.ext; simp [e₂]
        have hf2 : e₂ x = Sum.inl ⟨x.1, hxp⟩ := e₂.eq_symm_apply.mp hs2.symm
        have hf1 : e₁ x = Sum.inl ⟨x.1, by omega⟩ :=
          e₁.eq_symm_apply.mp (by apply Fin.ext; simp [e₁])
        rw [hf2]
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_refl, id_eq]
        rw [hs2, hf1, Sum.map_inl]
        simp [e₁, hxp, Nat.le_of_lt hxp]
      · by_cases hxpeq : x.1 = p
        · have hs2 : e₂.symm (Sum.inr ⟨0, by omega⟩) = x := by
            apply Fin.ext; simp [e₂, hxpeq]
          have hf2 : e₂ x = Sum.inr ⟨0, by omega⟩ := e₂.eq_symm_apply.mp hs2.symm
          have hs2' : e₂.symm (Sum.inr (blockSwap 1 q ⟨0, by omega⟩)) = ⟨p + q, by omega⟩ := by
            apply Fin.ext; simp [e₂]
          have hf1 : e₁ ⟨p + q, by omega⟩ = Sum.inr 0 :=
            e₁.eq_symm_apply.mp (by apply Fin.ext; simp [e₁])
          rw [hf2]
          simp only [Equiv.sumCongr_apply, Equiv.coe_refl, id_eq, Sum.map_inr, hs2', hf1]
          simp [e₁, hxpeq, Nat.add_comm]
        · have hs2 : e₂.symm (Sum.inr ⟨x.1 - p, by omega⟩) = x := by
            apply Fin.ext; simp [e₂]; omega
          have hf2 : e₂ x = Sum.inr ⟨x.1 - p, by omega⟩ := e₂.eq_symm_apply.mp hs2.symm
          have hs2' : e₂.symm (Sum.inr (blockSwap 1 q ⟨x.1 - p, by omega⟩)) =
              ⟨x.1 - 1, by omega⟩ := by
            apply Fin.ext
            have hlt : ¬ (x.1 - p < 1) := by omega
            simp [e₂, hlt]
            omega
          have hf1 : e₁ ⟨x.1 - 1, by omega⟩ = Sum.inl ⟨x.1 - 1, by omega⟩ :=
            e₁.eq_symm_apply.mp (by apply Fin.ext; simp [e₁])
          rw [hf2]
          simp only [Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inr, Sum.map_inl, hs2', hf1]
          have hlt1 : ¬ (x.1 - 1 < p) := by omega
          have hlt2 : ¬ (x.1 < p + 1) := by omega
          simp [e₁, hlt1, hlt2]
          omega
    rw [hfact, map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr,
      Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl,
      Equiv.Perm.sign_refl, ih, sign_blockSwap_one, one_mul, mul_one, ← pow_add]
    congr 1
    ring

end SchoutenHalf

end SmoothMultivector

end

end Papers.arxiv_2510_08307
