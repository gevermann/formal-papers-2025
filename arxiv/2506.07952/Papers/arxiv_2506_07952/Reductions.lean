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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2506_07952.SmoothSubmodularity

import Mathlib.Data.Finset.Sort

/-!
# Reparametrizations, Integer-Lattice Reduction, and Discretization (`arXiv:2506.07952v1`)

Monotone and antitone separable reparametrization invariance (`prop:submod-composition`), canonical
finite-product lattice isomorphism `canonicalBoxOrderIso`, discrete integer-lattice reduction
(`corr:DSreductionDiscrete`), and continuous Lipschitz discretization from George Orfanides, Tim
Hoheisel, and Marwa El Halabi, *Discrete and Continuous Difference of Submodular Minimization*
(`arXiv:2506.07952v1`).

## Main declarations

- **Separable reparametrization**: `Papers.arxiv_2506_07952.prop_submod_composition_monotone`,
  `Papers.arxiv_2506_07952.prop_submod_composition_antitone`,
  `Papers.arxiv_2506_07952.prop_submod_composition`,
  `Papers.arxiv_2506_07952.prop_submod_composition_strictAnti`,
  `Papers.arxiv_2506_07952.erratum_submod_composition_nonsurjective`.
- **Canonical order isomorphism & discrete reduction**:
  `Papers.arxiv_2506_07952.canonicalCoordOrderIso`,
  `Papers.arxiv_2506_07952.canonicalBoxOrderIso`,
  `Papers.arxiv_2506_07952.canonicalBoxOrderIso_apply`,
  `Papers.arxiv_2506_07952.canonicalBoxOrderIso_symm_apply`,
  `Papers.arxiv_2506_07952.canonicalBoxOrderIso_coord_strictMono`,
  `Papers.arxiv_2506_07952.canonicalBoxOrderIso_le_iff`,
  `Papers.arxiv_2506_07952.corr_ds_reduction_discrete`.
- **Lipschitz discretization**: `Papers.arxiv_2506_07952.unitCube`,
  `Papers.arxiv_2506_07952.mem_unitCube_iff`,
  `Papers.arxiv_2506_07952.discretizePoint`,
  `Papers.arxiv_2506_07952.discretizePoint_mem_unitCube`,
  `Papers.arxiv_2506_07952.discretizePoint_monotone`,
  `Papers.arxiv_2506_07952.continuous_lipschitz_discretization`.

## Source correspondence

- `DSMinIntegerLattice.tex` & `appendix-proofs.tex` (`\label{prop:submod-composition}`,
  continuous discretization): all declarations.

## Formalization Notes

- `DSMinIntegerLattice.tex:18-21` & `appendix-proofs.tex:146`:
  the converse implication ("if `m` is strictly monotone and `F ∘ m` is submodular on `X'`, then
  `F` is submodular on `X`") omits surjectivity of `m : X' → X`
  (`erratum_submod_composition_nonsurjective`). Repaired in `prop_submod_composition` (and
  `prop_submod_composition_strictAnti`) via `Set.BijOn`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section Reparametrization

private lemma submod_iff_of_bij_lattice {α β : Type*} [Lattice α] [Lattice β]
    {S : Set α} {S' : Set β} {F : α → ℝ} {m : β → α}
    (hmap : ∀ x ∈ S', m x ∈ S) (hsurj : ∀ u ∈ S, ∃ x ∈ S', m x = u)
    (hpair : ∀ x ∈ S', ∀ y ∈ S',
      (m (x ⊔ y) = m x ⊔ m y ∧ m (x ⊓ y) = m x ⊓ m y) ∨
      (m (x ⊔ y) = m x ⊓ m y ∧ m (x ⊓ y) = m x ⊔ m y))
    (hincomp : ∀ x ∈ S', ∀ y ∈ S', (¬ m x ≤ m y ∧ ¬ m y ≤ m x) ↔ (¬ x ≤ y ∧ ¬ y ≤ x)) :
    (IsSubmodularOn S F ↔ IsSubmodularOn S' (F ∘ m)) ∧
      (IsStrictlySubmodularOn S F ↔ IsStrictlySubmodularOn S' (F ∘ m)) ∧
      (IsModularOn S F ↔ IsModularOn S' (F ∘ m)) := by
  simp only [isSubmodularOn_iff, isStrictlySubmodularOn_iff, isModularOn_iff]
  have hf_le : ∀ x ∈ S', ∀ y ∈ S', F (m (x ⊔ y)) + F (m (x ⊓ y)) =
      F (m x ⊔ m y) + F (m x ⊓ m y) := fun x hx y hy ↦ by
    rcases hpair x hx y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, add_comm]]
  refine ⟨⟨fun h x hx y hy ↦ ?_, fun h u hu v hv ↦ ?_⟩,
    ⟨fun h x hx y hy h₁ h₂ ↦ ?_, fun h u hu v hv h₁ h₂ ↦ ?_⟩,
    ⟨fun h x hx y hy ↦ ?_, fun h u hu v hv ↦ ?_⟩⟩
  · simpa only [Function.comp_apply, hf_le x hx y hy] using h (m x) (hmap x hx) (m y) (hmap y hy)
  · obtain ⟨x, hx, rfl⟩ := hsurj u hu; obtain ⟨y, hy, rfl⟩ := hsurj v hv
    simpa only [Function.comp_apply, hf_le x hx y hy] using h x hx y hy
  · obtain ⟨hm1, hm2⟩ := (hincomp x hx y hy).mpr ⟨h₁, h₂⟩
    simpa only [Function.comp_apply, hf_le x hx y hy] using
      h (m x) (hmap x hx) (m y) (hmap y hy) hm1 hm2
  · obtain ⟨x, hx, rfl⟩ := hsurj u hu; obtain ⟨y, hy, rfl⟩ := hsurj v hv
    obtain ⟨g1, g2⟩ := (hincomp x hx y hy).mp ⟨h₁, h₂⟩
    simpa only [Function.comp_apply, hf_le x hx y hy] using h x hx y hy g1 g2
  · simpa only [Function.comp_apply, hf_le x hx y hy] using h (m x) (hmap x hx) (m y) (hmap y hy)
  · obtain ⟨x, hx, rfl⟩ := hsurj u hu; obtain ⟨y, hy, rfl⟩ := hsurj v hv
    simpa only [Function.comp_apply, hf_le x hx y hy] using h x hx y hy

/-- **Monotone separable composition**: applying coordinatewise monotone maps preserves
submodularity and modularity on product sets. -/
theorem prop_submod_composition_monotone {n : ℕ} {X X' : Fin n → Set ℝ}
    {F : (Fin n → ℝ) → ℝ} {mCoord : Fin n → ℝ → ℝ}
    (hm_mem : ∀ i, ∀ t ∈ X' i, mCoord i t ∈ X i) (hm_mono : ∀ i, MonotoneOn (mCoord i) (X' i)) :
    let m : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ mCoord i (x i)
    (IsSubmodularOn (Set.univ.pi X) F → IsSubmodularOn (Set.univ.pi X') (F ∘ m)) ∧
      (IsModularOn (Set.univ.pi X) F → IsModularOn (Set.univ.pi X') (F ∘ m)) := by
  intro m
  rw [isSubmodularOn_iff, isSubmodularOn_iff, isModularOn_iff, isModularOn_iff]
  have hmap : ∀ x ∈ Set.univ.pi X', m x ∈ Set.univ.pi X :=
    fun x hx i _ ↦ hm_mem i (x i) (hx i (Set.mem_univ _))
  have hsup : ∀ x ∈ Set.univ.pi X', ∀ y ∈ Set.univ.pi X', m (x ⊔ y) = m x ⊔ m y := fun x hx y hy ↦
    funext fun i ↦ (hm_mono i).map_max (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _))
  have hinf : ∀ x ∈ Set.univ.pi X', ∀ y ∈ Set.univ.pi X', m (x ⊓ y) = m x ⊓ m y := fun x hx y hy ↦
    funext fun i ↦ (hm_mono i).map_min (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _))
  exact ⟨fun h x hx y hy ↦ by
      simpa [hsup x hx y hy, hinf x hx y hy] using h _ (hmap x hx) _ (hmap y hy),
    fun h x hx y hy ↦ by
      simpa [hsup x hx y hy, hinf x hx y hy] using h _ (hmap x hx) _ (hmap y hy)⟩

/-- **Antitone separable composition**: applying coordinatewise antitone maps preserves
submodularity and modularity on product sets. -/
theorem prop_submod_composition_antitone {n : ℕ} {X X' : Fin n → Set ℝ}
    {F : (Fin n → ℝ) → ℝ} {mCoord : Fin n → ℝ → ℝ}
    (hm_mem : ∀ i, ∀ t ∈ X' i, mCoord i t ∈ X i) (hm_anti : ∀ i, AntitoneOn (mCoord i) (X' i)) :
    let m : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ mCoord i (x i)
    (IsSubmodularOn (Set.univ.pi X) F → IsSubmodularOn (Set.univ.pi X') (F ∘ m)) ∧
      (IsModularOn (Set.univ.pi X) F → IsModularOn (Set.univ.pi X') (F ∘ m)) := by
  intro m
  rw [isSubmodularOn_iff, isSubmodularOn_iff, isModularOn_iff, isModularOn_iff]
  have hmap : ∀ x ∈ Set.univ.pi X', m x ∈ Set.univ.pi X :=
    fun x hx i _ ↦ hm_mem i (x i) (hx i (Set.mem_univ _))
  have hsup : ∀ x ∈ Set.univ.pi X', ∀ y ∈ Set.univ.pi X', m (x ⊔ y) = m x ⊓ m y := fun x hx y hy ↦
    funext fun i ↦ (hm_anti i).map_max (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _))
  have hinf : ∀ x ∈ Set.univ.pi X', ∀ y ∈ Set.univ.pi X', m (x ⊓ y) = m x ⊔ m y := fun x hx y hy ↦
    funext fun i ↦ (hm_anti i).map_min (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _))
  exact ⟨fun h x hx y hy ↦ by
      simpa [hsup x hx y hy, hinf x hx y hy, add_comm] using h _ (hmap x hx) _ (hmap y hy),
    fun h x hx y hy ↦ by
      simpa [hsup x hx y hy, hinf x hx y hy, add_comm] using h _ (hmap x hx) _ (hmap y hy)⟩

/-- **Separable monotone bijection invariance**: a coordinatewise strictly increasing bijection
between product domains preserves submodularity, strict submodularity, and modularity. -/
theorem prop_submod_composition {n : ℕ} {X X' : Fin n → Set ℝ}
    {F : (Fin n → ℝ) → ℝ} {mCoord : Fin n → ℝ → ℝ}
    (hm_strict : ∀ i, StrictMonoOn (mCoord i) (X' i))
    (hm_bij : ∀ i, Set.BijOn (mCoord i) (X' i) (X i)) :
    let m : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ mCoord i (x i)
    (IsSubmodularOn (Set.univ.pi X) F ↔ IsSubmodularOn (Set.univ.pi X') (F ∘ m)) ∧
      (IsStrictlySubmodularOn (Set.univ.pi X) F ↔
        IsStrictlySubmodularOn (Set.univ.pi X') (F ∘ m)) ∧
      (IsModularOn (Set.univ.pi X) F ↔ IsModularOn (Set.univ.pi X') (F ∘ m)) := by
  intro m
  refine submod_iff_of_bij_lattice (fun x hx i _ ↦ (hm_bij i).mapsTo (hx i (Set.mem_univ _)))
    (fun u hu ↦ ?_) (fun x hx y hy ↦ Or.inl ⟨funext fun i ↦
      (hm_strict i).monotoneOn.map_max (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _)),
      funext fun i ↦
        (hm_strict i).monotoneOn.map_min (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _))⟩)
    (fun x hx y hy ↦ ?_)
  · choose x hx_mem hx_eq using fun i ↦ (hm_bij i).surjOn (hu i (Set.mem_univ _))
    exact ⟨x, fun i _ ↦ hx_mem i, funext hx_eq⟩
  · have hle : ∀ a ∈ Set.univ.pi X', ∀ b ∈ Set.univ.pi X', m a ≤ m b ↔ a ≤ b := fun a ha b hb ↦
      ⟨fun h i ↦ ((hm_strict i).le_iff_le (ha i (Set.mem_univ _)) (hb i (Set.mem_univ _))).mp (h i),
       fun h i ↦ ((hm_strict i).le_iff_le (ha i (Set.mem_univ _)) (hb i (Set.mem_univ _))).mpr
         (h i)⟩
    rw [hle x hx y hy, hle y hy x hx]

/-- **Separable antitone bijection invariance**: a coordinatewise strictly decreasing bijection
between product domains preserves submodularity, strict submodularity, and modularity. -/
theorem prop_submod_composition_strictAnti {n : ℕ} {X X' : Fin n → Set ℝ}
    {F : (Fin n → ℝ) → ℝ} {mCoord : Fin n → ℝ → ℝ}
    (hm_strict : ∀ i, StrictAntiOn (mCoord i) (X' i))
    (hm_bij : ∀ i, Set.BijOn (mCoord i) (X' i) (X i)) :
    let m : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ mCoord i (x i)
    (IsSubmodularOn (Set.univ.pi X) F ↔ IsSubmodularOn (Set.univ.pi X') (F ∘ m)) ∧
      (IsStrictlySubmodularOn (Set.univ.pi X) F ↔
        IsStrictlySubmodularOn (Set.univ.pi X') (F ∘ m)) ∧
      (IsModularOn (Set.univ.pi X) F ↔ IsModularOn (Set.univ.pi X') (F ∘ m)) := by
  intro m
  refine submod_iff_of_bij_lattice (fun x hx i _ ↦ (hm_bij i).mapsTo (hx i (Set.mem_univ _)))
    (fun u hu ↦ ?_) (fun x hx y hy ↦ Or.inr ⟨funext fun i ↦
      (hm_strict i).antitoneOn.map_max (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _)),
      funext fun i ↦
        (hm_strict i).antitoneOn.map_min (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _))⟩)
    (fun x hx y hy ↦ ?_)
  · choose x hx_mem hx_eq using fun i ↦ (hm_bij i).surjOn (hu i (Set.mem_univ _))
    exact ⟨x, fun i _ ↦ hx_mem i, funext hx_eq⟩
  · have hle : ∀ a ∈ Set.univ.pi X', ∀ b ∈ Set.univ.pi X', m a ≤ m b ↔ b ≤ a := fun a ha b hb ↦
      ⟨fun h i ↦ ((hm_strict i).le_iff_ge (ha i (Set.mem_univ _)) (hb i (Set.mem_univ _))).mp (h i),
       fun h i ↦ ((hm_strict i).le_iff_ge (ha i (Set.mem_univ _)) (hb i (Set.mem_univ _))).mpr
         (h i)⟩
    rw [hle x hx y hy, hle y hy x hx, and_comm]

/-- **Counterexample to the non-surjective converse of `prop:submod-composition`
(`DSMinIntegerLattice.tex:18-21`, `appendix-proofs.tex:146`)**: on compact intervals
`X_i = X'_i = [0, 1]` (`n = 2`), `m_i(t) = t / 2` maps `X'_i → X_i` and is strictly increasing,
and normalized `F(x_0, x_1) = max(0, x_0 - 1/2) * max(0, x_1 - 1/2)` satisfies `(F ∘ m) = 0`
(hence `IsSubmodularOn (Set.univ.pi X') (F ∘ m)`), while `F` is not submodular on
`Set.univ.pi X` (`F(1, 1) + F(0, 0) = 1/4 > 0 = F(1, 0) + F(0, 1)`). -/
theorem erratum_submod_composition_nonsurjective :
    let X : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
    let X' : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
    let mCoord : Fin 2 → ℝ → ℝ := fun _ t ↦ t / 2
    let m : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ mCoord i (x i)
    let F : (Fin 2 → ℝ) → ℝ := fun x ↦ max 0 (x 0 - 1 / 2) * max 0 (x 1 - 1 / 2)
    (∀ i, IsCompact (X i) ∧ IsCompact (X' i)) ∧
      (∀ i, ∀ t ∈ X' i, mCoord i t ∈ X i) ∧
      (∀ i, StrictMonoOn (mCoord i) (X' i)) ∧
      IsNormalizedOn (Set.univ.pi X) F ∧
      IsSubmodularOn (Set.univ.pi X') (F ∘ m) ∧
      ¬ IsSubmodularOn (Set.univ.pi X) F := by
  intro X X' mCoord m F
  refine ⟨fun _ ↦ ⟨isCompact_Icc, isCompact_Icc⟩,
    fun _ t ht ↦ by
      dsimp only [mCoord, X, X'] at ht ⊢; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun _ a _ b _ hab ↦ by dsimp only [mCoord]; linarith,
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun x hx i ↦ (hx i (Set.mem_univ i)).1, ?_⟩, ?_, ?_⟩
  · dsimp only [F]; simp only [Pi.zero_apply]
    rw [max_eq_left (by norm_num : (0 : ℝ) - 1 / 2 ≤ 0)]; ring
  · refine (isSubmodularOn_iff _ _).2 fun x hx y hy ↦ ?_
    have hzero : ∀ z ∈ Set.univ.pi X', (F ∘ m) z = 0 := fun z hz ↦ by
      have hz0 := (hz 0 (Set.mem_univ 0)).2
      dsimp only [Function.comp_apply, F, m, mCoord]
      rw [max_eq_left (by linarith : z 0 / 2 - 1 / 2 ≤ 0), zero_mul]
    have hsup : x ⊔ y ∈ Set.univ.pi X' := fun i _ ↦
      ⟨le_trans (hx i (Set.mem_univ i)).1 (le_max_left _ _),
        max_le (hx i (Set.mem_univ i)).2 (hy i (Set.mem_univ i)).2⟩
    have hinf : x ⊓ y ∈ Set.univ.pi X' := fun i _ ↦
      ⟨le_inf (hx i (Set.mem_univ i)).1 (hy i (Set.mem_univ i)).1,
        le_trans (min_le_left _ _) (hx i (Set.mem_univ i)).2⟩
    rw [hzero (x ⊔ y) hsup, hzero (x ⊓ y) hinf, hzero x hx, hzero y hy]
  · intro hsub
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    have hu : u ∈ Set.univ.pi X := fun i _ ↦ by
      dsimp only [u, X]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    have hv : v ∈ Set.univ.pi X := fun i _ ↦ by
      dsimp only [v, X]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    have hle := (isSubmodularOn_iff _ _).1 hsub u hu v hv
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hsup : (u ⊔ v) 0 = 1 ∧ (u ⊔ v) 1 = 1 := by simp [u, v, h10]
    have hinf : (u ⊓ v) 0 = 0 ∧ (u ⊓ v) 1 = 0 := by simp [u, v, h10]
    dsimp only [F] at hle
    rw [hsup.1, hsup.2, hinf.1, hinf.2] at hle
    simp only [u, v, ↓reduceIte, h10] at hle
    norm_num at hle

end Reparametrization

section CanonicalLatticeReduction

/-- Canonical order isomorphism from `Fin X.ncard` to a finite set `X ⊂ ℝ`. -/
noncomputable def canonicalCoordOrderIso {X : Set ℝ} (hX : X.Finite) : Fin X.ncard ≃o X :=
  (hX.toFinset.orderIsoOfFin (Set.ncard_eq_toFinset_card X hX).symm).trans
    (Set.orderIsoOfEq (s := (hX.toFinset : Set ℝ)) (t := X) hX.coe_toFinset)

/-- The canonical coordinatewise strictly increasing bijection
`(∀ i, Fin (X i).ncard) ≃o Set.univ.pi X` for finite coordinate sets `X i ⊂ ℝ`. -/
noncomputable def canonicalBoxOrderIso {n : ℕ} (X : Fin n → Set ℝ) (hX : ∀ i, (X i).Finite) :
    (∀ i, Fin (X i).ncard) ≃o Set.univ.pi X where
  toFun a := ⟨fun i ↦ (canonicalCoordOrderIso (hX i) (a i)).1,
    fun i _ ↦ (canonicalCoordOrderIso (hX i) (a i)).2⟩
  invFun x i := (canonicalCoordOrderIso (hX i)).symm ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
  left_inv a := by ext i; simp
  right_inv x := by ext i; simp
  map_rel_iff' := by
    intro a b
    change (∀ i, (canonicalCoordOrderIso (hX i) (a i)).1 ≤
      (canonicalCoordOrderIso (hX i) (b i)).1) ↔ ∀ i, a i ≤ b i
    exact forall_congr' fun i ↦ (canonicalCoordOrderIso (hX i)).le_iff_le

@[simp]
theorem canonicalBoxOrderIso_apply {n : ℕ} (X : Fin n → Set ℝ) (hX : ∀ i, (X i).Finite)
    (a : ∀ i, Fin (X i).ncard) (i : Fin n) :
    (canonicalBoxOrderIso X hX a : Fin n → ℝ) i = (canonicalCoordOrderIso (hX i) (a i)).1 := rfl

@[simp]
theorem canonicalBoxOrderIso_symm_apply {n : ℕ} (X : Fin n → Set ℝ) (hX : ∀ i, (X i).Finite)
    (x : Set.univ.pi X) (i : Fin n) :
    (canonicalBoxOrderIso X hX).symm x i =
      (canonicalCoordOrderIso (hX i)).symm ⟨x.1 i, x.2 i (Set.mem_univ i)⟩ := rfl

/-- Coordinatewise strict monotonicity of `canonicalBoxOrderIso`. -/
theorem canonicalBoxOrderIso_coord_strictMono {n : ℕ} (X : Fin n → Set ℝ)
    (hX : ∀ i, (X i).Finite) (i : Fin n) :
    StrictMono (fun k : Fin (X i).ncard ↦ (canonicalCoordOrderIso (hX i) k).1) :=
  fun _ _ h ↦ (canonicalCoordOrderIso (hX i)).strictMono h

/-- Order reflection of `canonicalBoxOrderIso` on ambient vectors in `Fin n → ℝ`. -/
theorem canonicalBoxOrderIso_le_iff {n : ℕ} (X : Fin n → Set ℝ) (hX : ∀ i, (X i).Finite)
    (y₁ y₂ : ∀ i, Fin (X i).ncard) :
    (canonicalBoxOrderIso X hX y₁ : Fin n → ℝ) ≤ (canonicalBoxOrderIso X hX y₂ : Fin n → ℝ) ↔
      y₁ ≤ y₂ :=
  (canonicalBoxOrderIso X hX).le_iff_le

/-- **Integer-lattice reduction for discrete domains (`corr:DSreductionDiscrete`)**: minimizing
a submodular or DS function on `Set.univ.pi X` is equivalent via
`m := Subtype.val ∘ canonicalBoxOrderIso X _` to minimizing `F ∘ m` on `∀ i, Fin (X i).ncard`. -/
theorem corr_ds_reduction_discrete {n : ℕ} {X : Fin n → Set ℝ}
    (hX : ∀ i, (X i).Finite ∧ (X i).Nonempty) (F : (Fin n → ℝ) → ℝ) :
    let m : (∀ i, Fin (X i).ncard) → (Fin n → ℝ) :=
      fun y ↦ (canonicalBoxOrderIso X (fun i ↦ (hX i).1) y : Fin n → ℝ)
    (IsSubmodularOn (Set.univ.pi X) F ↔ IsSubmodularOn Set.univ (F ∘ m)) ∧
      (IsDSOn (Set.univ.pi X) F ↔ IsDSOn Set.univ (F ∘ m)) ∧
      sInf (F '' Set.univ.pi X) = sInf ((F ∘ m) '' Set.univ) ∧
      (∀ y : ∀ i, Fin (X i).ncard,
        IsMinOn (F ∘ m) Set.univ y ↔ IsMinOn F (Set.univ.pi X) (m y)) := by
  classical
  intro m
  let hXf : ∀ i, (X i).Finite := fun i ↦ (hX i).1
  let e := canonicalBoxOrderIso X hXf
  have hm_mem : ∀ y, m y ∈ Set.univ.pi X := fun y ↦ (e y).2
  have hm_surj : ∀ x ∈ Set.univ.pi X, ∃ y ∈ Set.univ, m y = x := fun x hx ↦
    ⟨e.symm ⟨x, hx⟩, Set.mem_univ _, by simp [m, e]⟩
  have hpair : ∀ y₁ y₂ : ∀ i, Fin (X i).ncard,
      m (y₁ ⊔ y₂) = m y₁ ⊔ m y₂ ∧ m (y₁ ⊓ y₂) = m y₁ ⊓ m y₂ := fun y₁ y₂ ↦
    ⟨funext fun i ↦ Subtype.ext_iff.mp ((canonicalCoordOrderIso (hXf i)).monotone.map_max),
      funext fun i ↦ Subtype.ext_iff.mp ((canonicalCoordOrderIso (hXf i)).monotone.map_min)⟩
  have hsub_gen : ∀ G : (Fin n → ℝ) → ℝ,
      IsSubmodularOn (Set.univ.pi X) G ↔ IsSubmodularOn Set.univ (G ∘ m) := fun G ↦
    (submod_iff_of_bij_lattice (fun y _ ↦ hm_mem y) hm_surj (fun y₁ _ y₂ _ ↦ Or.inl (hpair y₁ y₂))
      (fun y₁ _ y₂ _ ↦ by
        simp only [m, canonicalBoxOrderIso_le_iff])).1
  have hnorm_iff : ∀ G : (Fin n → ℝ) → ℝ,
      IsNormalizedOn (Set.univ.pi X) G ↔ IsNormalizedOn Set.univ (G ∘ m) := fun G ↦ by
    rw [isNormalizedOn_iff, isNormalizedOn_iff]
    constructor
    · rintro ⟨xMin, hxMin, hmin, hG0⟩; obtain ⟨y, _, hy⟩ := hm_surj xMin hxMin
      exact ⟨y, Set.mem_univ _, fun z _ ↦
        (canonicalBoxOrderIso_le_iff X hXf y z).mp (by rw [← hy] at hmin; exact hmin _ (hm_mem z)),
        by simp [Function.comp_apply, hy, hG0]⟩
    · rintro ⟨y, _, hymin, hG0⟩
      exact ⟨m y, hm_mem y, fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := hm_surj x hx
        exact (canonicalBoxOrderIso_le_iff X hXf y z).mpr (hymin z (Set.mem_univ _)), hG0⟩
  have hds_iff : IsDSOn (Set.univ.pi X) F ↔ IsDSOn Set.univ (F ∘ m) := by
    rw [isDSOn_iff, isDSOn_iff]
    constructor
    · rintro ⟨G, H, hGn, hHn, hGs, hHs, heq⟩
      exact ⟨G ∘ m, H ∘ m, (hnorm_iff G).mp hGn, (hnorm_iff H).mp hHn,
        (hsub_gen G).mp hGs, (hsub_gen H).mp hHs, fun y _ ↦ heq (m y) (hm_mem y)⟩
    · rintro ⟨G', H', hGn', hHn', hGs', hHs', heq'⟩
      let lift : ((∀ i, Fin (X i).ncard) → ℝ) → (Fin n → ℝ) → ℝ := fun g x ↦
        if hx : x ∈ Set.univ.pi X then g (e.symm ⟨x, hx⟩) else 0
      have hlift : ∀ g, lift g ∘ m = g := fun g ↦ funext fun y ↦ by
        dsimp only [Function.comp_apply, lift]; split_ifs with h
        · congr 1; exact e.symm_apply_apply y
        · exact (h (hm_mem y)).elim
      refine ⟨lift G', lift H', (hnorm_iff _).mpr (by simpa [hlift] using hGn'),
        (hnorm_iff _).mpr (by simpa [hlift] using hHn'),
        (hsub_gen _).mpr (by simpa [hlift] using hGs'),
        (hsub_gen _).mpr (by simpa [hlift] using hHs'), fun x hx ↦ ?_⟩
      obtain ⟨y, _, rfl⟩ := hm_surj x hx
      have heq_y : lift G' (m y) - lift H' (m y) = G' y - H' y := by
        change (lift G' ∘ m) y - (lift H' ∘ m) y = G' y - H' y; rw [hlift G', hlift H']
      rw [heq_y]; exact heq' y (Set.mem_univ y)
  have himage : (F ∘ m) '' Set.univ = F '' Set.univ.pi X := by
    ext r; simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨m y, hm_mem y, hy⟩,
      fun ⟨x, hx, hfx⟩ ↦ let ⟨y, _, hy⟩ := hm_surj x hx; ⟨y, hy ▸ hfx⟩⟩
  have hmin_iff : ∀ y, IsMinOn (F ∘ m) Set.univ y ↔ IsMinOn F (Set.univ.pi X) (m y) := fun y ↦ by
    simp only [isMinOn_iff, Set.mem_univ, forall_true_left, Function.comp_apply]
    exact ⟨fun h x hx ↦ let ⟨z, _, hz⟩ := hm_surj x hx; hz ▸ h z, fun h z ↦ h (m z) (hm_mem z)⟩
  exact ⟨hsub_gen F, hds_iff, by rw [himage], hmin_iff⟩

end CanonicalLatticeReduction

section ContinuousDiscretization

/-- The unit hypercube `[0, 1]^n` in `Fin n → ℝ`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := boxIcc 0 1

theorem unitCube_def (n : ℕ) : unitCube n = boxIcc 0 1 := rfl

@[simp, grind =] theorem mem_unitCube_iff {n : ℕ} (x : Fin n → ℝ) :
    x ∈ unitCube n ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by simp [unitCube, mem_boxIcc_iff]

/-- Map `x : Fin n → Fin k` into `[0, 1]^n`, returning `0` when `k ≤ 1` to guard `/ 0`. -/
noncomputable def discretizePoint {n : ℕ} (k : ℕ) (x : Fin n → Fin k) : Fin n → ℝ :=
  fun i ↦ if k ≤ 1 then 0 else (x i : ℝ) / ((k : ℝ) - 1)

theorem discretizePoint_def {n : ℕ} (k : ℕ) (x : Fin n → Fin k) (i : Fin n) :
    discretizePoint k x i = if k ≤ 1 then 0 else (x i : ℝ) / ((k : ℝ) - 1) := rfl

/-- `discretizePoint k x` always lies in `unitCube n`. -/
theorem discretizePoint_mem_unitCube {n : ℕ} (k : ℕ) (x : Fin n → Fin k) :
    discretizePoint k x ∈ unitCube n := by
  rw [mem_unitCube_iff]; intro i; by_cases hk : k ≤ 1
  · simp [discretizePoint_def, hk]
  · have hden : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast Nat.lt_of_not_ge hk
      linarith
    have hnum_le : ((x i : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
      have h2 : ((x i : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_pred_of_lt (x i).isLt
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h2
    simp only [discretizePoint_def, hk, ↓reduceIte]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr hnum_le⟩

/-- `discretizePoint k` is monotone. -/
theorem discretizePoint_monotone {n : ℕ} (k : ℕ) : Monotone (discretizePoint (n := n) k) :=
  fun _ _ hxy i ↦ by
    by_cases hk : k ≤ 1
    · simp [discretizePoint_def, hk]
    · have hden : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast Nat.lt_of_not_ge hk
        linarith
      simp only [discretizePoint_def, hk, ↓reduceIte]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hxy i) hden.le

/-- **Continuous Lipschitz discretization (`DSMinIntegerLattice.tex:45-50`)**. -/
theorem continuous_lipschitz_discretization {n : ℕ} {F : (Fin n → ℝ) → ℝ} {L ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε)
    (hLip : ∀ x ∈ unitCube n, ∀ y ∈ unitCube n, |F x - F y| ≤ L * ‖x - y‖) :
    let k : ℕ := Nat.ceil (L / ε) + 1
    let F' : (Fin n → Fin k) → ℝ := fun x ↦ F (discretizePoint k x)
    (IsSubmodularOn (unitCube n) F → IsSubmodularOn Set.univ F') ∧
      (IsDSOn (unitCube n) F → IsDSOn Set.univ F') ∧
      sInf (Set.range F') - ε / 2 ≤ sInf (F '' unitCube n) ∧
      sInf (F '' unitCube n) ≤ sInf (Set.range F') ∧
      (∃ xstar : Fin n → Fin k, IsMinOn F' Set.univ xstar) ∧
      (∀ xstar : Fin n → Fin k, IsMinOn F' Set.univ xstar →
        discretizePoint k xstar ∈ unitCube n ∧
          F (discretizePoint k xstar) ≤ sInf (F '' unitCube n) + ε / 2) := by
  intro k F'; have : NeZero k := ⟨(Nat.succ_pos _ : 0 < k).ne'⟩
  have hcm : Monotone (fun t : Fin k ↦ if k ≤ 1 then (0 : ℝ) else (t : ℝ) / ((k : ℝ) - 1)) :=
    fun t₁ t₂ ht ↦ by
      by_cases hk : k ≤ 1
      · simp [hk]
      · have hden : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast Nat.lt_of_not_ge hk
          linarith
        simp only [hk, ↓reduceIte]
        exact div_le_div_of_nonneg_right (by exact_mod_cast ht) hden.le
  have hdiscr_sup : ∀ x y : Fin n → Fin k,
      discretizePoint k (x ⊔ y) = discretizePoint k x ⊔ discretizePoint k y :=
    fun x y ↦ funext fun i ↦ hcm.map_max
  have hdiscr_inf : ∀ x y : Fin n → Fin k,
      discretizePoint k (x ⊓ y) = discretizePoint k x ⊓ discretizePoint k y :=
    fun x y ↦ funext fun i ↦ hcm.map_min
  have hsub_pres : ∀ G : (Fin n → ℝ) → ℝ, IsSubmodularOn (unitCube n) G →
      IsSubmodularOn Set.univ (fun x : Fin n → Fin k ↦ G (discretizePoint k x)) := by
    intro G hG; rw [isSubmodularOn_iff] at hG ⊢; intro x _ y _
    simpa only [hdiscr_sup, hdiscr_inf] using
      hG _ (discretizePoint_mem_unitCube k x) _ (discretizePoint_mem_unitCube k y)
  have hdiscr_zero : discretizePoint k (0 : Fin n → Fin k) = 0 := by
    ext i; by_cases hk : k ≤ 1 <;> simp [discretizePoint_def, hk]
  have hds_pres : IsDSOn (unitCube n) F → IsDSOn Set.univ F' := by
    rw [isDSOn_iff, isDSOn_iff]
    rintro ⟨G, H, hGn, hHn, hGs, hHs, heq⟩
    have hnorm0 : ∀ g : (Fin n → ℝ) → ℝ, IsNormalizedOn (unitCube n) g →
        IsNormalizedOn Set.univ (fun x : Fin n → Fin k ↦ g (discretizePoint k x)) := by
      intro g; rw [isNormalizedOn_iff, isNormalizedOn_iff]
      rintro ⟨xMin, hxMin, hmin, hg0⟩
      obtain rfl : xMin = 0 := le_antisymm
        (hmin 0 ((mem_unitCube_iff _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩))
        (fun i ↦ ((mem_unitCube_iff _).mp hxMin i).1)
      exact ⟨0, Set.mem_univ _, fun y _ i ↦ Fin.zero_le (y i), by simp [hdiscr_zero, hg0]⟩
    exact ⟨fun x ↦ G (discretizePoint k x), fun x ↦ H (discretizePoint k x),
      hnorm0 G hGn, hnorm0 H hHn, hsub_pres G hGs, hsub_pres H hHs,
      fun x _ ↦ heq _ (discretizePoint_mem_unitCube k x)⟩
  have h0cube : (0 : Fin n → ℝ) ∈ unitCube n :=
    (mem_unitCube_iff _).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have him_ne : (F '' unitCube n).Nonempty := ⟨F 0, 0, h0cube, rfl⟩
  have him_bdd : BddBelow (F '' unitCube n) := by
    refine ⟨F 0 - L, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x - 0‖ ≤ 1 := by
      rw [sub_zero, pi_norm_le_iff_of_nonneg zero_le_one]; intro i
      have hxi := (mem_unitCube_iff x).mp hx i
      rw [Real.norm_eq_abs, abs_of_nonneg hxi.1]; exact hxi.2
    linarith [(abs_le.mp ((hLip x hx 0 h0cube).trans (mul_le_of_le_one_right hL hx_norm))).1]
  have hrange_ne : (Set.range F').Nonempty := ⟨F' 0, 0, rfl⟩
  have hrange_bdd : BddBelow (Set.range F') := (Set.finite_range F').bddBelow
  have happrox : ∀ x ∈ unitCube n, ∃ y : Fin n → Fin k, |F x - F' y| ≤ ε / 2 := by
    intro x hx; by_cases hk : k ≤ 1
    · have hceil0 : Nat.ceil (L / ε) = 0 := by omega
      have hL0 : L = 0 := le_antisymm
        (by simpa using (div_le_iff₀ hε).mp (Nat.ceil_eq_zero.mp hceil0)) hL
      refine ⟨0, ?_⟩
      have hdiff := hLip x hx (discretizePoint k 0) (discretizePoint_mem_unitCube k 0)
      rw [hL0, zero_mul] at hdiff
      have h0 : |F x - F' 0| = 0 := le_antisymm hdiff (abs_nonneg _); dsimp [F']; linarith
    · let m : ℕ := k - 1; have hm_eq : m = Nat.ceil (L / ε) := by omega
      have hm_pos : 0 < m := by omega
      have hm_real : (m : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hm_rpos : (0 : ℝ) < m := by exact_mod_cast hm_pos
      have hcoord : ∀ i : Fin n, ∃ q : Fin k,
          |x i - discretizePoint k (fun _ ↦ q) i| ≤ 1 / (2 * (m : ℝ)) := fun i ↦ by
        have hxi := (mem_unitCube_iff x).mp hx i; let q_nat := Nat.floor ((m : ℝ) * x i + 1 / 2)
        have hq_nn : 0 ≤ (m : ℝ) * x i + 1 / 2 := by nlinarith [hm_rpos.le, hxi.1]
        have hq_lt : q_nat < k := by
          have hlt_real : (m : ℝ) * x i + 1 / 2 < ((m + 1 : ℕ) : ℝ) := by
            push_cast; nlinarith [hm_rpos.le, hxi.2]
          have hlt_nat : q_nat < m + 1 := (Nat.floor_lt hq_nn).mpr hlt_real
          omega
        refine ⟨⟨q_nat, hq_lt⟩, ?_⟩; simp only [discretizePoint_def, hk, ↓reduceIte, ← hm_real]
        have hfl₁ : (q_nat : ℝ) ≤ (m : ℝ) * x i + 1 / 2 := Nat.floor_le hq_nn
        have hfl₂ : (m : ℝ) * x i + 1 / 2 < (q_nat : ℝ) + 1 := Nat.lt_floor_add_one _
        have habs : |(m : ℝ) * x i - (q_nat : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [show x i - (q_nat : ℝ) / (m : ℝ) = ((m : ℝ) * x i - (q_nat : ℝ)) / (m : ℝ) by
            field_simp [hm_rpos.ne'], abs_div, abs_of_pos hm_rpos,
          show (1 : ℝ) / (2 * (m : ℝ)) = (1 / 2 : ℝ) / (m : ℝ) by ring]
        exact div_le_div_of_nonneg_right habs hm_rpos.le
      choose y hy_bound using hcoord; refine ⟨y, ?_⟩
      have hnorm : ‖x - discretizePoint k y‖ ≤ 1 / (2 * (m : ℝ)) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; simpa [Real.norm_eq_abs, discretizePoint_def] using hy_bound i
      have hLm : L ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp (hm_eq ▸ Nat.le_ceil (L / ε))
      have h2 : L * (1 / (2 * (m : ℝ))) ≤ ε / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      exact (hLip x hx (discretizePoint k y) (discretizePoint_mem_unitCube k y)).trans
        ((mul_le_mul_of_nonneg_left hnorm hL).trans h2)
  have hle_inf : sInf (Set.range F') - ε / 2 ≤ sInf (F '' unitCube n) :=
    le_csInf him_ne fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ let ⟨y, hy⟩ := happrox x hx
      by linarith [csInf_le hrange_bdd ⟨y, rfl⟩, (abs_le.mp hy).1]
  have hinf_le : sInf (F '' unitCube n) ≤ sInf (Set.range F') :=
    le_csInf hrange_ne fun _ ⟨y, hy⟩ ↦
      hy ▸ csInf_le him_bdd ⟨discretizePoint k y, discretizePoint_mem_unitCube k y, rfl⟩
  have hex_min : ∃ xstar : Fin n → Fin k, IsMinOn F' Set.univ xstar :=
    let ⟨xstar, _, hxstar⟩ := Finset.univ.exists_min_image F' Finset.univ_nonempty
    ⟨xstar, fun y _ ↦ hxstar y (Finset.mem_univ y)⟩
  refine ⟨hsub_pres F, hds_pres, hle_inf, hinf_le, hex_min, fun xstar hxstar ↦
    ⟨discretizePoint_mem_unitCube k xstar, ?_⟩⟩
  have hF'eq : F' xstar = sInf (Set.range F') :=
    le_antisymm (le_csInf hrange_ne fun _ ⟨y, hy⟩ ↦ hy ▸ hxstar (Set.mem_univ y))
      (csInf_le hrange_bdd ⟨xstar, rfl⟩)
  change F' xstar ≤ sInf (F '' unitCube n) + ε / 2; linarith

end ContinuousDiscretization

end Papers.arxiv_2506_07952
