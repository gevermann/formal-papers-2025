module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Radu Curticapean, Julian
   Dörfler, and Christian Ikenmeyer, "Which Graph Motif Parameters Count？", lipics-mfcs-2025-23,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.23. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_23.Ramsey
public import Papers.lipics_mfcs_2025_23.SetInstantiator
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Classification Theorems (Lemmas 22 & 24, Theorems 16 & 13)

Formalizes:
- **Lemma 22 (`lemma_22`)**: Combining Proposition 21 (poset Ramsey theorem) and Lemma 19
  (set-instantiators) shows that any polynomial-time type-2 NTM computing a pure ordered graph
  motif parameter `φ` agrees on `P(G)` with a `P(G)`-good ordered graph motif parameter `Ψ`.
- **Lemma 24 (`lemma_24`)**: Every bad pure ordered graph motif parameter fails to be computed
  by any polynomial-time type-2 NTM on some finite graph.
- **Theorem 16 (`theorem_16`)**: Dichotomy for pure ordered graph motif parameters in `Pr-#P^•`.
- **Theorem 13 (`theorem_13`, `theorem_13_promise`)**: Main dichotomy for pure unordered graph
  motif parameters in `#P^•` and `Pr-#P^•`.
-/

public section

namespace Papers.lipics_mfcs_2025_23

open Cslib Cslib.Complexity

/-- An ordered graph motif parameter is **nonnegative integer-valued** if it evaluates to `ℕ` on
every finite ordered graph. -/
@[expose] def OrderedGraphMotifParam.IsNonnegIntValued (φ : OrderedGraphMotifParam) : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), ∃ n : ℕ, φ.eval G = n

/-- A graph motif parameter is **nonnegative integer-valued** if it evaluates to `ℕ` on every
finite graph. -/
@[expose] def GraphMotifParam.IsNonnegIntValued (φ : GraphMotifParam) : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), ∃ n : ℕ, φ.eval G = n

/-! ### Canonical normalization of induced subgraphs into `FinGraph` -/

private noncomputable def subOrderIso {N : ℕ} (S : Finset (Fin N)) :
    Fin S.card ≃o (S : Set (Fin N)) :=
  { toEquiv :=
      { toFun := fun i => ⟨(S.orderIsoOfFin rfl i).1, (S.orderIsoOfFin rfl i).2⟩
        invFun := fun x => (S.orderIsoOfFin rfl).symm ⟨x.1, x.2⟩
        left_inv := fun i => (S.orderIsoOfFin rfl).symm_apply_apply i
        right_inv := fun x => Subtype.ext
          (congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x.1, x.2⟩)) }
    map_rel_iff' := fun {_ _} => (S.orderIsoOfFin rfl).le_iff_le }

private noncomputable def induceFinGraph {N : ℕ} (G : SimpleGraph (Fin N))
    (S : Finset (Fin N)) : FinGraph :=
  ⟨S.card, (G.induce (S : Set (Fin N))).comap (subOrderIso S)⟩

private noncomputable def induceFinGraph_iso {N : ℕ} (G : SimpleGraph (Fin N))
    (S : Finset (Fin N)) :
    (induceFinGraph G S).2 ≃og G.induce (S : Set (Fin N)) :=
  { toRelIso := subOrderIso S
    map_adj_iff' := fun {_ _} => Iff.rfl }

private lemma induceFinGraph_eq_iff {N₁ N₂ : ℕ} (G₁ : SimpleGraph (Fin N₁))
    (G₂ : SimpleGraph (Fin N₂)) (S₁ : Finset (Fin N₁)) (S₂ : Finset (Fin N₂)) :
    induceFinGraph G₁ S₁ = induceFinGraph G₂ S₂ ↔
      Nonempty (G₁.induce (S₁ : Set (Fin N₁)) ≃og G₂.induce (S₂ : Set (Fin N₂))) := by
  rw [← finGraph_ordIso_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨(induceFinGraph_iso G₁ S₁).symm.trans (e.trans (induceFinGraph_iso G₂ S₂))⟩
  · rintro ⟨e⟩
    exact ⟨(induceFinGraph_iso G₁ S₁).trans (e.trans (induceFinGraph_iso G₂ S₂).symm)⟩

private noncomputable def induceImageFinset {N₁ N₂ : ℕ} {G₁ : SimpleGraph (Fin N₁)}
    {G₂ : SimpleGraph (Fin N₂)} (f : G₁ ↪og G₂) (S : Finset (Fin N₁)) :
    G₁.induce (S : Set (Fin N₁)) ≃og G₂.induce ((S.image f : Finset (Fin N₂)) : Set (Fin N₂)) :=
  { toEquiv :=
      { toFun := fun x => ⟨f x.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem f x.2)⟩
        invFun := fun y =>
          let hmem := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
          ⟨Classical.choose hmem, (Classical.choose_spec hmem).1⟩
        left_inv := fun x => Subtype.ext (f.injective (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_coe.mpr (Finset.mem_image_of_mem f x.2)))).2)
        right_inv := fun y => Subtype.ext (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_coe.mp y.2))).2 }
    map_rel_iff' := fun {a b} => by
      change f a.1 ≤ f b.1 ↔ a.1 ≤ b.1
      exact f.strictMono.le_iff_le
    map_adj_iff' := fun {a b} => f.map_adj_iff }

private lemma eval_congr_ordIso {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (φ : OrderedGraphMotifParam) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃og G₂) :
    φ.eval G₁ = φ.eval G₂ := by
  rw [OrderedGraphMotifParam.eval_eq, OrderedGraphMotifParam.eval_eq]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [orderedIndCount_congr_left t.1.2 e]

private noncomputable def univInduceIso {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) : G ≃og G.induce ((Finset.univ : Finset V) : Set V) where
  toEquiv :=
    { toFun := fun v => ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
      invFun := fun v => v.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := fun {_ _} => Iff.rfl
  map_adj_iff' := fun {_ _} => Iff.rfl

private noncomputable def finRangeEmbIso {W V : Type*} [Fintype W]
    [LinearOrder W] [LinearOrder V] {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪og G) :
    H ≃og G.induce ((Finset.univ.image f : Finset V) : Set V) :=
  have hrange : Set.range f = ((Finset.univ.image f : Finset V) : Set V) := by
    ext v
    simp
  hrange ▸ f.isoInduceRange

/-! ### Lemma 22: Extraction of a `P(G)`-good ordered motif parameter from a `Type2NTM` -/

private lemma card_perc_finite {g j : ℕ} (M : Type2NTM)
    (inst : Finset (Fin g) → SimpleGraph (Fin j))
    (perc : CompPath → Option (Finset (Fin g)))
    (hacc : ∀ S τ,
      M.isAcceptingPath (graphOracle (inst S)) j τ ↔ ∃ S₀, perc τ = some S₀ ∧ S₀ ⊆ S)
    (S₀ : Finset (Fin g)) :
    Finite { τ : CompPath // perc τ = some S₀ } := by
  have hfin_acc : Finite { τ : CompPath // M.isAcceptingPath (graphOracle (inst S₀)) j τ } := by
    refine Finite.of_injective
      (fun τ : { τ : CompPath // M.isAcceptingPath (graphOracle (inst S₀)) j τ } =>
        Classical.choose τ.2)
      (fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ heq => Subtype.ext (by
        change τ₁ = τ₂
        dsimp only at heq
        rw [(Classical.choose_spec h₁).2, (Classical.choose_spec h₂).2, heq]))
  refine Finite.of_injective
    (fun τ : { τ : CompPath // perc τ = some S₀ } =>
      (⟨τ.1, (hacc S₀ τ.1).mpr ⟨S₀, τ.2, Finset.Subset.refl S₀⟩⟩ :
        { τ : CompPath // M.isAcceptingPath (graphOracle (inst S₀)) j τ }))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

/-- **Lemma 22**: Given a pure ordered graph motif parameter `φ`, a `Type2NTM` computing `φ` on
all valid graph oracles, and a finite ordered graph `G`, there exist `j`, an instantiation
`inst : P(G) → OG_{=j}`, and a `P(G)`-good ordered graph motif parameter `Ψ` matching `M` and `φ`
on every induced subgraph of `G`. -/
theorem lemma_22 {g : ℕ} (φ : OrderedGraphMotifParam) (hpure : φ.IsPure) (M : Type2NTM)
    (hM : ∀ (j : ℕ) (H : SimpleGraph (Fin j)), (M.accCount (graphOracle H) j : ℚ) = φ.eval H)
    (G : SimpleGraph (Fin g)) :
    ∃ (j : ℕ) (inst : Finset (Fin g) → SimpleGraph (Fin j)) (Ψ : OrderedGraphMotifParam),
      Ψ.IsGoodOn (fun p => Nonempty (p.2 ↪og G)) ∧
      (∀ S : Finset (Fin g),
        (M.accCount (graphOracle (inst S)) j : ℚ) = Ψ.eval (G.induce (S : Set (Fin g)))) ∧
      (∀ S : Finset (Fin g), φ.eval (inst S) = φ.eval (G.induce (S : Set (Fin g)))) := by
  classical
  let B := Finset.univ.sup fun S : Finset (Fin g) =>
    Int.toNat (φ.eval (G.induce (S : Set (Fin g)))).num
  obtain ⟨N', H, hRamsey⟩ := proposition_21 g G B
  obtain ⟨SI⟩ := lemma_19 φ hpure M hM H
  let Φ : Set (Fin N') → Fin (B + 1) := fun A =>
    ⟨min (M.accCount (graphOracle (SI.inst A.toFinset)) SI.j) B,
      Nat.lt_succ_of_le (min_le_right _ _)⟩
  obtain ⟨G_Φ, hG_Φ⟩ := hRamsey Φ
  let mapSet : Finset (Fin g) → Finset (Fin N') := fun S => S.image G_Φ
  let inst : Finset (Fin g) → SimpleGraph (Fin SI.j) := fun S => SI.inst (mapSet S)
  have heval_inst : ∀ S : Finset (Fin g),
      φ.eval (inst S) = φ.eval (G.induce (S : Set (Fin g))) := fun S => by
    calc φ.eval (SI.inst (mapSet S))
        = φ.eval (H.induce ((mapSet S : Finset (Fin N')) : Set (Fin N'))) := SI.eval_eq (mapSet S)
      _ = φ.eval (G.induce (S : Set (Fin g))) :=
          eval_congr_ordIso φ (induceImageFinset G_Φ S).symm
  have hacc_le_B : ∀ S : Finset (Fin g), M.accCount (graphOracle (inst S)) SI.j ≤ B := fun S => by
    have h1 := hM SI.j (inst S)
    rw [heval_inst S] at h1
    have hnat : M.accCount (graphOracle (inst S)) SI.j =
        Int.toNat (φ.eval (G.induce (S : Set (Fin g)))).num := by
      have := congrArg Rat.num h1
      change ((M.accCount (graphOracle (inst S)) SI.j : ℤ) : ℚ).num = _ at this
      simpa using congrArg Int.toNat this
    rw [hnat]
    exact Finset.le_sup (f := fun S : Finset (Fin g) =>
      Int.toNat (φ.eval (G.induce (S : Set (Fin g)))).num) (Finset.mem_univ S)
  have hacc_iso_eq : ∀ S₁ S₂ : Finset (Fin g),
      induceFinGraph G S₁ = induceFinGraph G S₂ →
      M.accCount (graphOracle (inst S₁)) SI.j = M.accCount (graphOracle (inst S₂)) SI.j := by
    intro S₁ S₂ heq
    rw [induceFinGraph_eq_iff] at heq
    obtain ⟨e⟩ := heq
    have hA1 : ((mapSet S₁ : Finset (Fin N')) : Set (Fin N')) ⊆ Set.range G_Φ := by
      rintro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact ⟨u, rfl⟩
    have hA2 : ((mapSet S₂ : Finset (Fin N')) : Set (Fin N')) ⊆ Set.range G_Φ := by
      rintro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact ⟨u, rfl⟩
    have hisoH : Nonempty (H.induce ((mapSet S₁ : Finset (Fin N')) : Set (Fin N')) ≃og
        H.induce ((mapSet S₂ : Finset (Fin N')) : Set (Fin N'))) :=
      ⟨(induceImageFinset G_Φ S₁).symm.trans (e.trans (induceImageFinset G_Φ S₂))⟩
    have hΦ := hG_Φ ((mapSet S₁ : Finset (Fin N')) : Set (Fin N'))
      ((mapSet S₂ : Finset (Fin N')) : Set (Fin N')) hA1 hA2 hisoH
    have hval := congrArg Fin.val hΦ
    dsimp only [Φ] at hval
    have htf : ∀ (T : Finset (Fin N')) [Fintype ↑(T : Set (Fin N'))],
        (T : Set (Fin N')).toFinset = T := fun T _ => by ext x; simp
    simp only [htf] at hval
    rwa [min_eq_left (hacc_le_B S₁), min_eq_left (hacc_le_B S₂)] at hval
  let paths (S : Finset (Fin g)) : ℕ :=
    Nat.card { τ : CompPath // SI.perc τ = some (mapSet S) }
  have hacc_sum : ∀ S : Finset (Fin g),
      M.accCount (graphOracle (inst S)) SI.j = ∑ T ∈ S.powerset, paths T := by
    intro S
    rw [Type2NTM.accCount_eq_card_isAcceptingPath]
    have hfin_fib : ∀ T : { T : Finset (Fin g) // T ∈ S.powerset },
        Finite { τ : CompPath // SI.perc τ = some (mapSet T.1) } :=
      fun T => card_perc_finite M SI.inst SI.perc SI.accept_iff (mapSet T.1)
    have hfiber_heq : ∀ (τ : CompPath) (A B : Finset (Fin g)) (_hAB : A = B)
        (p : SI.perc τ = some (mapSet A)) (q : SI.perc τ = some (mapSet B)),
        (⟨τ, p⟩ : { t : CompPath // SI.perc t = some (mapSet A) }) ≍
          (⟨τ, q⟩ : { t : CompPath // SI.perc t = some (mapSet B) }) := by
      rintro τ A _ rfl p q
      rfl
    have heq_sigma : { τ : CompPath // M.isAcceptingPath (graphOracle (inst S)) SI.j τ } ≃
        (T : { T : Finset (Fin g) // T ∈ S.powerset }) ×
          { τ : CompPath // SI.perc τ = some (mapSet T.1) } :=
      { toFun := fun ⟨τ, hτ⟩ =>
          let hperc := (SI.accept_iff (mapSet S) τ).mp hτ
          let T₀ := Classical.choose hperc
          let hT₀ := Classical.choose_spec hperc
          let T : Finset (Fin g) := S.filter fun u => G_Φ u ∈ T₀
          have hT_sub : T ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
          have hT_img : mapSet T = T₀ := by
            ext v
            simp only [mapSet, T, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨u, ⟨_, huT⟩, rfl⟩; exact huT
            · intro hv
              obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp (hT₀.2 hv)
              exact ⟨u, ⟨huS, hv⟩, rfl⟩
          ⟨⟨T, hT_sub⟩, ⟨τ, hT_img ▸ hT₀.1⟩⟩
        invFun := fun ⟨⟨T, hT⟩, ⟨τ, hτ⟩⟩ =>
          ⟨τ, (SI.accept_iff (mapSet S) τ).mpr
            ⟨mapSet T, hτ, Finset.image_subset_image (Finset.mem_powerset.mp hT)⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨T, hT⟩, ⟨τ, hτ⟩⟩ => by
          dsimp only
          let hperc := (SI.accept_iff (mapSet S) τ).mp ((SI.accept_iff (mapSet S) τ).mpr
            ⟨mapSet T, hτ, Finset.image_subset_image (Finset.mem_powerset.mp hT)⟩)
          have hT₀_eq : Classical.choose hperc = mapSet T := by
            have hs := (Classical.choose_spec hperc).1
            exact Option.some.inj (hs.symm.trans hτ)
          have hT_eq : (S.filter fun u => G_Φ u ∈ Classical.choose hperc) = T := by
            ext u
            rw [hT₀_eq]
            simp only [Finset.mem_filter, mapSet, Finset.mem_image,
              G_Φ.injective.eq_iff, exists_eq_right]
            exact ⟨fun h => h.2, fun hu => ⟨Finset.mem_powerset.mp hT hu, hu⟩⟩
          exact Sigma.ext (Subtype.ext hT_eq) (hfiber_heq τ _ T hT_eq _ hτ) }
    rw [Nat.card_congr heq_sigma, @Nat.card_sigma _ _ _ hfin_fib]
    exact Finset.sum_coe_sort S.powerset paths
  have hpaths_iso : ∀ k : ℕ, ∀ S₁ S₂ : Finset (Fin g),
      S₁.card ≤ k → induceFinGraph G S₁ = induceFinGraph G S₂ → paths S₁ = paths S₂ := by
    intro k
    induction k with
    | zero =>
      intro S₁ S₂ hcard heq
      have hS₁ : S₁ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hcard2 : S₂.card = 0 := by
        rw [induceFinGraph_eq_iff] at heq
        obtain ⟨e⟩ := heq
        have := Fintype.card_congr e.toEquiv
        simpa [Fintype.card_coe, hS₁] using this.symm
      have hS₂ : S₂ = ∅ := Finset.card_eq_zero.mp hcard2
      subst hS₁; subst hS₂; rfl
    | succ k ih =>
      intro S₁ S₂ hcard heq
      have hacc := hacc_iso_eq S₁ S₂ heq
      rw [hacc_sum S₁, hacc_sum S₂] at hacc
      rw [← Finset.add_sum_erase S₁.powerset paths (Finset.mem_powerset.mpr le_rfl),
        ← Finset.add_sum_erase S₂.powerset paths (Finset.mem_powerset.mpr le_rfl)] at hacc
      have heq' := heq
      rw [induceFinGraph_eq_iff] at heq'
      obtain ⟨e⟩ := heq'
      have hrest : ∑ T₁ ∈ S₁.powerset.erase S₁, paths T₁ =
          ∑ T₂ ∈ S₂.powerset.erase S₂, paths T₂ := by
        let bij : Finset (Fin g) → Finset (Fin g) := fun T₁ =>
          Finset.univ.filter fun y => ∃ x ∈ T₁, ∃ hx : x ∈ S₁, (e ⟨x, hx⟩).1 = y
        have hbij_mem : ∀ T₁ ∈ S₁.powerset.erase S₁, bij T₁ ∈ S₂.powerset.erase S₂ := by
          intro T₁ hT₁
          obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hT₁
          have hT₁_sub : T₁ ⊆ S₁ := Finset.mem_powerset.mp hsub
          have hsub2 : bij T₁ ⊆ S₂ := by
            intro y hy
            obtain ⟨x, _, hx₁, rfl⟩ := (Finset.mem_filter.mp hy).2
            exact (e ⟨x, hx₁⟩).2
          have hssub : T₁ ⊂ S₁ := Finset.ssubset_iff_subset_ne.mpr ⟨hT₁_sub, hne⟩
          obtain ⟨z, hzS₁, hzT₁⟩ := Finset.exists_of_ssubset hssub
          refine Finset.mem_erase.mpr ⟨fun heq2 => ?_, Finset.mem_powerset.mpr hsub2⟩
          have hz_mem : (e ⟨z, hzS₁⟩).1 ∈ bij T₁ := by rw [heq2]; exact (e ⟨z, hzS₁⟩).2
          obtain ⟨x, hxT₁, hxS₁, hxz⟩ := (Finset.mem_filter.mp hz_mem).2
          have hzx : x = z := congrArg Subtype.val (e.injective (Subtype.ext hxz))
          exact hzT₁ (hzx ▸ hxT₁)
        have hbij_inj : ∀ T₁ ∈ S₁.powerset.erase S₁, ∀ T₁' ∈ S₁.powerset.erase S₁,
            bij T₁ = bij T₁' → T₁ = T₁' := by
          intro T₁ hT₁ T₁' hT₁' hbij_eq
          have hsub1 : T₁ ⊆ S₁ := Finset.mem_powerset.mp (Finset.mem_erase.mp hT₁).2
          have hsub1' : T₁' ⊆ S₁ := Finset.mem_powerset.mp (Finset.mem_erase.mp hT₁').2
          ext x
          constructor
          · intro hx
            have hy : (e ⟨x, hsub1 hx⟩).1 ∈ bij T₁' := by
              rw [← hbij_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, hsub1 hx, rfl⟩⟩
            obtain ⟨x', hx', hxS', hxx'⟩ := (Finset.mem_filter.mp hy).2
            have heqx : x' = x := congrArg Subtype.val (e.injective (Subtype.ext hxx'))
            exact heqx ▸ hx'
          · intro hx
            have hy : (e ⟨x, hsub1' hx⟩).1 ∈ bij T₁ := by
              rw [hbij_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, hsub1' hx, rfl⟩⟩
            obtain ⟨x', hx', hxS', hxx'⟩ := (Finset.mem_filter.mp hy).2
            have heqx : x' = x := congrArg Subtype.val (e.injective (Subtype.ext hxx'))
            exact heqx ▸ hx'
        have hbij_surj : ∀ T₂ ∈ S₂.powerset.erase S₂,
            ∃ T₁ ∈ S₁.powerset.erase S₁, bij T₁ = T₂ := by
          intro T₂ hT₂
          obtain ⟨hne2, hsub2_mem⟩ := Finset.mem_erase.mp hT₂
          have hsub2 : T₂ ⊆ S₂ := Finset.mem_powerset.mp hsub2_mem
          let T₁ : Finset (Fin g) := Finset.univ.filter fun x =>
            ∃ hx : x ∈ S₁, (e ⟨x, hx⟩).1 ∈ T₂
          have hT₁_sub : T₁ ⊆ S₁ := fun x hx => (Finset.mem_filter.mp hx).2.1
          have hssub2 : T₂ ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, hne2⟩
          obtain ⟨w, hwS₂, hwT₂⟩ := Finset.exists_of_ssubset hssub2
          have hT₁_ne : T₁ ≠ S₁ := by
            intro heq1
            have hw1 : (e.symm ⟨w, hwS₂⟩).1 ∈ T₁ := by rw [heq1]; exact (e.symm ⟨w, hwS₂⟩).2
            obtain ⟨hwS₁, hwin⟩ := (Finset.mem_filter.mp hw1).2
            have heq_w : (e ⟨(e.symm ⟨w, hwS₂⟩).1, hwS₁⟩).1 = w :=
              congrArg Subtype.val (e.apply_symm_apply ⟨w, hwS₂⟩)
            exact hwT₂ (heq_w ▸ hwin)
          have hbijT₁ : bij T₁ = T₂ := by
            ext y
            simp only [bij, T₁, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, ⟨hx₁, hy⟩, hx₁', rfl⟩; exact hy
            · intro hy
              have hyS₂ := hsub2 hy
              have heq_y : (e (e.symm ⟨y, hyS₂⟩)).1 = y :=
                congrArg Subtype.val (e.toRelIso.apply_symm_apply ⟨y, hyS₂⟩)
              refine ⟨(e.symm ⟨y, hyS₂⟩).1, ⟨(e.symm ⟨y, hyS₂⟩).2, heq_y.symm ▸ hy⟩,
                (e.symm ⟨y, hyS₂⟩).2, heq_y⟩
          exact ⟨T₁, Finset.mem_erase.mpr ⟨hT₁_ne, Finset.mem_powerset.mpr hT₁_sub⟩, hbijT₁⟩
        refine Finset.sum_bij (fun T₁ _ => bij T₁) hbij_mem hbij_inj
          (fun T₂ hT₂ => let ⟨T₁, h1, h2⟩ := hbij_surj T₂ hT₂; ⟨T₁, h1, h2⟩)
          fun T₁ hT₁ => ?_
        obtain ⟨hne1, hsub1_mem⟩ := Finset.mem_erase.mp hT₁
        have hsub1 : T₁ ⊆ S₁ := Finset.mem_powerset.mp hsub1_mem
        have hT₁_lt : T₁.card ≤ k := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, hne1⟩)
          omega
        have hiso12 : induceFinGraph G T₁ = induceFinGraph G (bij T₁) := by
          rw [induceFinGraph_eq_iff]
          have hsub_bij : (bij T₁ : Set (Fin g)) ⊆ S₂ := by
            intro y hy
            obtain ⟨x, _, hx₁, rfl⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
            exact (e ⟨x, hx₁⟩).2
          have hinv_mem : ∀ y : (bij T₁ : Set (Fin g)),
              (e.symm ⟨y.1, hsub_bij y.2⟩).1 ∈ (T₁ : Set (Fin g)) := by
            intro y
            obtain ⟨x, hxT, hx₁, hxy⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).2
            have heq_sub : e.symm ⟨y.1, hsub_bij y.2⟩ = ⟨x, hx₁⟩ :=
              e.symm_apply_eq.mpr (Subtype.ext hxy.symm)
            rw [congrArg Subtype.val heq_sub]
            exact hxT
          refine ⟨{
            toEquiv :=
              { toFun := fun x =>
                  ⟨(e ⟨x.1, hsub1 x.2⟩).1,
                    Finset.mem_coe.mpr (Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, ⟨x.1, x.2, hsub1 x.2, rfl⟩⟩)⟩
                invFun := fun y => ⟨(e.symm ⟨y.1, hsub_bij y.2⟩).1, hinv_mem y⟩
                left_inv := fun x => Subtype.ext (by
                  dsimp only
                  exact congrArg Subtype.val (e.toRelIso.symm_apply_apply ⟨x.1, hsub1 x.2⟩))
                right_inv := fun y => Subtype.ext (by
                  dsimp only
                  exact congrArg Subtype.val (e.toRelIso.apply_symm_apply ⟨y.1, hsub_bij y.2⟩)) }
            map_rel_iff' := fun {a b} => by
              change (e ⟨a.1, hsub1 a.2⟩).1 ≤ (e ⟨b.1, hsub1 b.2⟩).1 ↔ a.1 ≤ b.1
              exact e.le_iff_le
            map_adj_iff' := fun {a b} => by
              change G.Adj (e ⟨a.1, hsub1 a.2⟩).1 (e ⟨b.1, hsub1 b.2⟩).1 ↔ G.Adj a.1 b.1
              exact e.map_adj_iff }⟩
        exact ih T₁ (bij T₁) hT₁_lt hiso12
      rw [hrest] at hacc
      exact Nat.add_right_cancel hacc
  let P_set : Finset FinGraph := Finset.univ.image (induceFinGraph G)
  let P_list : List FinGraph := P_set.toList
  have hP_nodup : P_list.Nodup := Finset.nodup_toList P_set
  let coeffNat : FinGraph → ℕ := fun p =>
    if h : ∃ S : Finset (Fin g), induceFinGraph G S = p then paths (Classical.choose h) else 0
  have hcoeff_eq : ∀ S : Finset (Fin g), coeffNat (induceFinGraph G S) = paths S := fun S => by
    have hex : ∃ S₀ : Finset (Fin g), induceFinGraph G S₀ = induceFinGraph G S := ⟨S, rfl⟩
    by_cases h1 : ∃ S₀ : Finset (Fin g), induceFinGraph G S₀ = induceFinGraph G S
    · simp only [coeffNat, h1, ↓reduceDIte]
      exact hpaths_iso (Classical.choose h1).card _ _ le_rfl (Classical.choose_spec h1)
    · exact absurd hex h1
  let Ψ : OrderedGraphMotifParam :=
    { terms := P_list.map fun p => (p, (coeffNat p : ℚ))
      pairwise_noniso := by
        have hp : ((P_list.map fun p => (p, (coeffNat p : ℚ))).map Prod.fst).Nodup := by
          rw [List.map_map]
          change (P_list.map id).Nodup
          simpa using hP_nodup
        rw [List.nodup_iff_pairwise_ne] at hp
        exact hp.imp_of_mem fun {p} _ {q} _ hne =>
          ⟨fun e => hne (finGraph_ordIso_iff.mp ⟨e⟩)⟩ }
  refine ⟨SI.j, inst, Ψ, ?_, ?_, heval_inst⟩
  · refine ⟨fun p hp => ?_, fun t ht => ?_⟩
    · rw [OrderedGraphMotifParam.mem_supp_iff] at hp
      obtain ⟨⟨q, α⟩, hq_mem, _, rfl⟩ := hp
      simp only [Ψ, List.mem_map] at hq_mem
      obtain ⟨p', hp', hpeq⟩ := hq_mem
      obtain ⟨rfl, _⟩ := Prod.mk.inj hpeq
      have hp'_mem : p' ∈ P_set := Finset.mem_toList.mp hp'
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hp'_mem
      exact ⟨(induceFinGraph_iso G S).toOrderedGraphEmb.trans (OrderedGraphEmb.induce G S)⟩
    · simp only [Ψ, List.mem_map] at ht
      obtain ⟨p, _, rfl⟩ := ht
      exact ⟨coeffNat p, rfl⟩
  · intro S
    rw [hacc_sum S]
    have hΨ_eval : Ψ.eval (G.induce (S : Set (Fin g))) =
        ∑ p ∈ P_set, (coeffNat p : ℚ) *
          (orderedIndCount p.2 (G.induce (S : Set (Fin g))) : ℚ) := by
      rw [OrderedGraphMotifParam.eval_eq]
      dsimp only [Ψ]
      rw [List.map_map, Function.comp_def]
      dsimp only
      rw [← List.sum_toFinset _ hP_nodup]
      congr 1
      ext p
      simp [P_list]
    rw [hΨ_eval]
    have hcount_eq : ∀ p ∈ P_set,
        orderedIndCount p.2 (G.induce (S : Set (Fin g))) =
          (S.powerset.filter fun T => induceFinGraph G T = p).card := by
      intro p _
      rw [orderedIndCount_def]
      have hcard_eq : Nat.card { A : Set (S : Set (Fin g)) //
            Nonempty (p.2 ≃og (G.induce (S : Set (Fin g))).induce A) } =
          Nat.card ↑(S.powerset.filter fun T => induceFinGraph G T = p) := by
        refine Nat.card_congr
          { toFun := fun ⟨A, hA⟩ =>
              let T := S.filter fun u => ∃ hu : u ∈ S, (⟨u, hu⟩ : (S : Set (Fin g))) ∈ A
              have hT_sub : T ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
              have hiso_AT : (G.induce (S : Set (Fin g))).induce A ≃og
                  G.induce (T : Set (Fin g)) :=
                { toEquiv :=
                    { toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                        ⟨x.1.2, x.1.2, x.2⟩)⟩
                      invFun := fun y => ⟨⟨y.1, (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).1⟩,
                        (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).2.2⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
                  map_rel_iff' := fun {_ _} => Iff.rfl
                  map_adj_iff' := fun {_ _} => Iff.rfl }
              have hT_ind : induceFinGraph G T = p := by
                rw [← finGraph_ordIso_iff]
                exact ⟨(induceFinGraph_iso G T).trans
                  (hiso_AT.symm.trans (Classical.choice hA).symm)⟩
              ⟨T, Finset.mem_filter.mpr ⟨hT_sub, hT_ind⟩⟩
            invFun := fun ⟨T, hT⟩ =>
              let hT' := Finset.mem_filter.mp hT
              have hT_sub : T ⊆ S := Finset.mem_powerset.mp hT'.1
              let A : Set (S : Set (Fin g)) := { x | x.1 ∈ T }
              have hiso_TA : G.induce (T : Set (Fin g)) ≃og
                  (G.induce (S : Set (Fin g))).induce A :=
                { toEquiv :=
                    { toFun := fun y => ⟨⟨y.1, hT_sub y.2⟩, y.2⟩
                      invFun := fun x => ⟨x.1.1, x.2⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
                  map_rel_iff' := fun {_ _} => Iff.rfl
                  map_adj_iff' := fun {_ _} => Iff.rfl }
              have hp_iso : p.2 ≃og (G.induce (S : Set (Fin g))).induce A := by
                have := finGraph_ordIso_iff.mpr hT'.2.symm
                exact (Classical.choice this).trans ((induceFinGraph_iso G T).trans hiso_TA)
              ⟨A, ⟨hp_iso⟩⟩
            left_inv := fun ⟨A, _⟩ => Subtype.ext <| Set.ext fun ⟨x, hx⟩ => by
              simp only [Finset.mem_filter]
              exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hx, hx, h⟩⟩
            right_inv := fun ⟨T, hT⟩ => Subtype.ext <| Finset.ext fun x => by
              have hT_sub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
              simp only [Finset.mem_filter, Set.mem_ofPred_eq]
              exact ⟨fun h => h.2.2, fun hx => ⟨hT_sub hx, hT_sub hx, hx⟩⟩ }
      rw [hcard_eq, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hnat_eq : ∑ T ∈ S.powerset, paths T =
        ∑ p ∈ P_set, coeffNat p * orderedIndCount p.2 (G.induce (S : Set (Fin g))) := by
      calc ∑ T ∈ S.powerset, paths T
          = ∑ T ∈ S.powerset, coeffNat (induceFinGraph G T) :=
            Finset.sum_congr rfl fun T _ => (hcoeff_eq T).symm
        _ = ∑ p ∈ P_set, ∑ _T ∈ S.powerset.filter (fun T => induceFinGraph G T = p),
              coeffNat p := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := induceFinGraph G)
              (fun T _ => Finset.mem_image_of_mem _ (Finset.mem_univ T))]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun T hT => ?_
            rw [(Finset.mem_filter.mp hT).2]
        _ = ∑ p ∈ P_set, coeffNat p * (S.powerset.filter fun T => induceFinGraph G T = p).card := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ p ∈ P_set, coeffNat p * orderedIndCount p.2 (G.induce (S : Set (Fin g))) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [hcount_eq p hp]
    rw [hnat_eq]
    push_cast
    rfl

/-! ### Lemma 24: Incomputability of bad pure ordered graph motif parameters -/

private lemma orderedIndCount_nonpure_padding_gt {g₁ M_bound : ℕ} (H₁ : SimpleGraph (Fin g₁))
    {k : ℕ} (p : SimpleGraph (Fin k)) (hp_nonpure : ¬ IsPureGraph p)
    (f : p ↪og H₁) :
    let m := M_bound + 2
    let ι : Fin g₁ ↪o Fin (g₁ * m) :=
      { toFun := fun i => ⟨i.1 * m, by
          have : i.1 * m + m = (i.1 + 1) * m := (Nat.succ_mul i.1 m).symm
          have h2 : (i.1 + 1) * m ≤ g₁ * m := Nat.mul_le_mul_right m i.2
          omega⟩
        inj' := fun a b h => Fin.ext (by
          have hval := congrArg Fin.val h
          dsimp only at hval
          exact Nat.eq_of_mul_eq_mul_right (by omega) hval)
        map_rel_iff' := fun {a b} => by
          change a.1 * m ≤ b.1 * m ↔ a ≤ b
          exact Nat.mul_le_mul_right_iff (by omega) }
    let H₂ : SimpleGraph (Fin (g₁ * m)) :=
      { Adj := fun u v => ∃ a b : Fin g₁, H₁.Adj a b ∧ ι a = u ∧ ι b = v
        symm := ⟨fun _ _ ⟨a, b, hadj, ha, hb⟩ => ⟨b, a, (H₁.adj_comm a b).mp hadj, hb, ha⟩⟩
        loopless := ⟨fun _ ⟨a, b, hadj, ha, hb⟩ => by
          have := ι.injective (ha.trans hb.symm)
          subst this
          exact H₁.loopless.irrefl a hadj⟩ }
    M_bound < orderedIndCount p H₂ := by
  intro m ι H₂
  simp only [isPureGraph_iff, not_forall, not_exists] at hp_nonpure
  obtain ⟨v₀, hv₀_iso⟩ := hp_nonpure
  have hcm : ∀ c : Fin (M_bound + 1), c.1 + 1 < m := fun c => by omega
  let embFun (c : Fin (M_bound + 1)) (x : Fin k) : Fin (g₁ * m) :=
    if x = v₀ then ⟨(f v₀).1 * m + (c.1 + 1), by
      have h1 : (f v₀).1 * m + (c.1 + 1) < (f v₀).1 * m + m := by omega
      have h2 : ((f v₀).1 + 1) * m ≤ g₁ * m := Nat.mul_le_mul_right m (f v₀).2
      linarith [Nat.succ_mul (f v₀).1 m]⟩
    else ι (f x)
  let emb (c : Fin (M_bound + 1)) : p ↪og H₂ :=
    { toFun := embFun c
      inj' := fun a b hab => by
        dsimp only [embFun] at hab
        by_cases ha : a = v₀ <;> by_cases hb : b = v₀
        · exact ha.trans hb.symm
        · exfalso
          have hval := congrArg Fin.val hab
          simp only [ha, ↓reduceIte, hb] at hval
          have hval_b : (ι (f b)).1 = (f b).1 * m := rfl
          rw [hval_b] at hval
          have hmod := congrArg (· % m) hval
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt (hcm c),
            Nat.mod_eq_of_lt (hcm c), Nat.mul_mod_left] at hmod
          omega
        · exfalso
          have hval := congrArg Fin.val hab
          simp only [ha, ↓reduceIte, hb] at hval
          have hval_a : (ι (f a)).1 = (f a).1 * m := rfl
          rw [hval_a] at hval
          have hmod := congrArg (· % m) hval
          rw [Nat.mul_mod_left, Nat.add_mod, Nat.mul_mod_left, zero_add,
            Nat.mod_eq_of_lt (hcm c), Nat.mod_eq_of_lt (hcm c)] at hmod
          omega
        · simp only [ha, ↓reduceIte, hb] at hab
          exact f.injective (ι.injective hab)
      map_rel_iff' := fun {a b} => by
        change embFun c a ≤ embFun c b ↔ a ≤ b
        dsimp only [embFun]
        by_cases ha : a = v₀ <;> by_cases hb : b = v₀
        · simp [ha, hb]
        · simp only [ha, ↓reduceIte, hb]
          change (f v₀).1 * m + (c.1 + 1) ≤ (f b).1 * m ↔ v₀ ≤ b
          constructor
          · intro hle
            by_contra hlt
            have hbv : b < v₀ := lt_of_not_ge hlt
            have hfb : (f b).1 + 1 ≤ (f v₀).1 := f.strictMono hbv
            have hmul : ((f b).1 + 1) * m ≤ (f v₀).1 * m := Nat.mul_le_mul_right m hfb
            nlinarith [Nat.succ_mul (f b).1 m]
          · intro hle
            have hlt : v₀ < b := lt_of_le_of_ne hle (Ne.symm hb)
            have hfb : (f v₀).1 + 1 ≤ (f b).1 := f.strictMono hlt
            have hmul : ((f v₀).1 + 1) * m ≤ (f b).1 * m := Nat.mul_le_mul_right m hfb
            have hcm' : c.1 + 1 ≤ m := le_of_lt (hcm c)
            nlinarith [Nat.succ_mul (f v₀).1 m]
        · simp only [ha, hb, ↓reduceIte]
          change (f a).1 * m ≤ (f v₀).1 * m + (c.1 + 1) ↔ a ≤ v₀
          constructor
          · intro hle
            by_contra hlt
            have hva : v₀ < a := lt_of_not_ge hlt
            have hfa : (f v₀).1 + 1 ≤ (f a).1 := f.strictMono hva
            have hmul : ((f v₀).1 + 1) * m ≤ (f a).1 * m := Nat.mul_le_mul_right m hfa
            have hcm' : c.1 + 1 < m := hcm c
            nlinarith [Nat.succ_mul (f v₀).1 m]
          · intro hle
            have hfa : (f a).1 ≤ (f v₀).1 := f.strictMono.monotone hle
            have hmul : (f a).1 * m ≤ (f v₀).1 * m := Nat.mul_le_mul_right m hfa
            omega
        · simp only [ha, ↓reduceIte, hb]
          exact ι.strictMono.le_iff_le.trans f.strictMono.le_iff_le
      map_adj_iff' := fun {a b} => by
        change H₂.Adj (embFun c a) (embFun c b) ↔ p.Adj a b
        dsimp only [embFun]
        by_cases ha : a = v₀ <;> by_cases hb : b = v₀
        · simp only [ha, hb, ↓reduceIte]
          constructor
          · rintro ⟨a', b', _, h1, _⟩
            have hmod := congrArg (· % m) (congrArg Fin.val h1)
            change (a'.1 * m) % m = ((f v₀).1 * m + (c.1 + 1)) % m at hmod
            rw [Nat.mul_mod_left, Nat.add_mod, Nat.mul_mod_left, zero_add,
              Nat.mod_eq_of_lt (hcm c), Nat.mod_eq_of_lt (hcm c)] at hmod
            omega
          · intro hadj
            exact absurd hadj (p.loopless.irrefl v₀)
        · simp only [ha, ↓reduceIte, hb]
          constructor
          · rintro ⟨a', b', _, h1, _⟩
            have hmod := congrArg (· % m) (congrArg Fin.val h1)
            change (a'.1 * m) % m = ((f v₀).1 * m + (c.1 + 1)) % m at hmod
            rw [Nat.mul_mod_left, Nat.add_mod, Nat.mul_mod_left, zero_add,
              Nat.mod_eq_of_lt (hcm c), Nat.mod_eq_of_lt (hcm c)] at hmod
            omega
          · intro hadj
            exact absurd hadj (hv₀_iso b)
        · simp only [ha, hb, ↓reduceIte]
          constructor
          · rintro ⟨a', b', _, _, h2⟩
            have hmod := congrArg (· % m) (congrArg Fin.val h2)
            change (b'.1 * m) % m = ((f v₀).1 * m + (c.1 + 1)) % m at hmod
            rw [Nat.mul_mod_left, Nat.add_mod, Nat.mul_mod_left, zero_add,
              Nat.mod_eq_of_lt (hcm c), Nat.mod_eq_of_lt (hcm c)] at hmod
            omega
          · intro hadj
            exact absurd ((p.adj_comm a v₀).mp hadj) (hv₀_iso a)
        · simp only [ha, ↓reduceIte, hb]
          constructor
          · rintro ⟨a', b', hadj', h1, h2⟩
            rw [ι.injective h1, ι.injective h2] at hadj'
            exact f.map_adj_iff.mp hadj'
          · intro hadj
            exact ⟨f a, f b, f.map_adj_iff.mpr hadj, rfl, rfl⟩ }
  rw [orderedIndCount_eq_card_emb]
  have hemb_inj : Function.Injective emb := fun c₁ c₂ heq => by
    have hpt := congrFun (congrArg DFunLike.coe heq) v₀
    have hval := congrArg Fin.val hpt
    change (embFun c₁ v₀).1 = (embFun c₂ v₀).1 at hval
    simp only [embFun, ↓reduceIte] at hval
    exact Fin.ext (by omega)
  have hle : M_bound + 1 ≤ Nat.card (p ↪og H₂) := by
    have : Finite (p ↪og H₂) :=
      Finite.of_injective (fun g : p ↪og H₂ => (g : Fin k → Fin (g₁ * m))) DFunLike.coe_injective
    have := Nat.card_le_card_of_injective emb hemb_inj
    simpa [Nat.card_fin] using this
  omega

/-- **Lemma 24**: If `φ` is a bad pure ordered graph motif parameter, then no polynomial-time
type-2 NTM `M` can agree with `φ` on all valid finite graph oracles. -/
theorem lemma_24 (φ : OrderedGraphMotifParam) (hpure : φ.IsPure)
    (hbad : ∃ t ∈ φ.terms, ¬ ∃ n : ℕ, t.2 = n) (M : Type2NTM) :
    ∃ (j : ℕ) (W : SimpleGraph (Fin j)), (M.accCount (graphOracle W) j : ℚ) ≠ φ.eval W := by
  classical
  by_contra hcomp
  push Not at hcomp
  obtain ⟨G₁, hG₁_pure, hWit⟩ := theorem_23 φ hpure hbad
  let g₁ := G₁.1
  let H₁ := G₁.2
  have hM_nat : ∀ S : Finset (Fin g₁), ∃ n : ℕ, φ.eval (H₁.induce (S : Set (Fin g₁))) = n := by
    intro S
    let iso : (induceFinGraph H₁ S).2 ≃og H₁.induce (S : Set (Fin g₁)) :=
      induceFinGraph_iso H₁ S
    refine ⟨M.accCount (graphOracle (induceFinGraph H₁ S).2) S.card, ?_⟩
    rw [eval_congr_ordIso φ iso.symm]
    exact (hcomp S.card (induceFinGraph H₁ S).2).symm
  let M_bound : ℕ := Finset.univ.sup fun S : Finset (Fin g₁) =>
    Int.toNat (φ.eval (H₁.induce (S : Set (Fin g₁)))).num
  have hlt_bound : ∀ S : Finset (Fin g₁),
      φ.eval (H₁.induce (S : Set (Fin g₁))) < (M_bound + 1 : ℚ) := by
    intro S
    obtain ⟨n, hn⟩ := hM_nat S
    have hnat_le : n ≤ M_bound := by
      have hnum : Int.toNat (φ.eval (H₁.induce (S : Set (Fin g₁)))).num = n := by
        rw [hn]; simp
      rw [← hnum]
      exact Finset.le_sup (f := fun S : Finset (Fin g₁) =>
        Int.toNat (φ.eval (H₁.induce (S : Set (Fin g₁)))).num) (Finset.mem_univ S)
    rw [hn]
    exact_mod_cast Nat.lt_succ_of_le hnat_le
  let m := M_bound + 2
  let ι : Fin g₁ ↪o Fin (g₁ * m) :=
    { toFun := fun i => ⟨i.1 * m, by
        have : i.1 * m + m = (i.1 + 1) * m := (Nat.succ_mul i.1 m).symm
        have h2 : (i.1 + 1) * m ≤ g₁ * m := Nat.mul_le_mul_right m i.2
        omega⟩
      inj' := fun a b h => Fin.ext (by
        have hval := congrArg Fin.val h
        dsimp only at hval
        exact Nat.eq_of_mul_eq_mul_right (by omega) hval)
      map_rel_iff' := fun {a b} => by
        change a.1 * m ≤ b.1 * m ↔ a ≤ b
        exact Nat.mul_le_mul_right_iff (by omega) }
  let H₂ : SimpleGraph (Fin (g₁ * m)) :=
    { Adj := fun u v => ∃ a b : Fin g₁, H₁.Adj a b ∧ ι a = u ∧ ι b = v
      symm := ⟨fun _ _ ⟨a, b, hadj, ha, hb⟩ => ⟨b, a, (H₁.adj_comm a b).mp hadj, hb, ha⟩⟩
      loopless := ⟨fun _ ⟨a, b, hadj, ha, hb⟩ => by
        have := ι.injective (ha.trans hb.symm)
        subst this
        exact H₁.loopless.irrefl a hadj⟩ }
  let ιEmb : H₁ ↪og H₂ :=
    { toRelEmbedding := ι
      map_adj_iff' := fun {a b} => by
        change (∃ a' b' : Fin g₁, H₁.Adj a' b' ∧ ι a' = ι a ∧ ι b' = ι b) ↔ H₁.Adj a b
        constructor
        · rintro ⟨a', b', hadj, ha, hb⟩
          rw [← ι.injective ha, ← ι.injective hb]
          exact hadj
        · intro hadj
          exact ⟨a, b, hadj, rfl, rfl⟩ }
  have hiso : ∀ v : Fin (g₁ * m), v ∉ Set.range ιEmb → ∀ w : Fin (g₁ * m), ¬ H₂.Adj v w := by
    rintro v hv w ⟨a, _, _, ha, _⟩
    exact hv ⟨a, ha⟩
  have heval_H₂ : φ.eval H₂ = φ.eval H₁ := by
    rw [OrderedGraphMotifParam.eval_eq, OrderedGraphMotifParam.eval_eq]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    by_cases h0 : t.2 = 0
    · simp [h0]
    · have ht_supp : t.1 ∈ φ.supp :=
        (OrderedGraphMotifParam.mem_supp_iff φ t.1).mpr ⟨t, ht, h0, rfl⟩
      rw [orderedIndCount_eq_of_isolated_padding (hpure t.1 ht_supp) ιEmb hiso]
  obtain ⟨j, inst, Ψ, hΨ_good, hΨ_acc, hΨ_φ⟩ := lemma_22 φ hpure M hcomp H₂
  by_cases hnonpure : ∃ p ∈ Ψ.supp, Nonempty (p.2 ↪og H₁) ∧ ¬ IsPureGraph p.2
  · obtain ⟨p, hp_supp, ⟨fp⟩, hp_np⟩ := hnonpure
    rw [OrderedGraphMotifParam.mem_supp_iff] at hp_supp
    obtain ⟨⟨q, β⟩, hq_mem, hβ_ne, rfl⟩ := hp_supp
    obtain ⟨c, hc⟩ := hΨ_good.2 (q, β) hq_mem
    dsimp only at hc hβ_ne
    have hc_pos : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · simp only [Nat.cast_zero] at hc
        exact absurd hc hβ_ne
      · exact hpos
    have hind_gt : M_bound < orderedIndCount q.2 H₂ :=
      orderedIndCount_nonpure_padding_gt H₁ q.2 hp_np fp
    have hterm_mem : β * (orderedIndCount q.2 H₂ : ℚ) ∈
        (Ψ.terms.map fun t => t.2 * (orderedIndCount t.1.2 H₂ : ℚ)) :=
      List.mem_map.mpr ⟨(q, β), hq_mem, rfl⟩
    have hnonneg_terms : ∀ x ∈ Ψ.terms.map (fun t => t.2 * (orderedIndCount t.1.2 H₂ : ℚ)),
        0 ≤ x := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨nt, hnt⟩ := hΨ_good.2 t ht
      rw [hnt]
      positivity
    have hsum_ge : β * (orderedIndCount q.2 H₂ : ℚ) ≤ Ψ.eval H₂ :=
      List.single_le_sum hnonneg_terms _ hterm_mem
    have hβ_ge : (1 : ℚ) ≤ β := by rw [hc]; exact_mod_cast hc_pos
    have hleft : (M_bound + 1 : ℚ) ≤ Ψ.eval H₂ := by
      have hord : (M_bound + 1 : ℚ) ≤ (orderedIndCount q.2 H₂ : ℚ) := by
        exact_mod_cast Nat.succ_le_of_lt hind_gt
      calc (M_bound + 1 : ℚ) ≤ (orderedIndCount q.2 H₂ : ℚ) := hord
        _ = 1 * (orderedIndCount q.2 H₂ : ℚ) := (one_mul _).symm
        _ ≤ β * (orderedIndCount q.2 H₂ : ℚ) :=
            mul_le_mul_of_nonneg_right hβ_ge (Nat.cast_nonneg _)
        _ ≤ Ψ.eval H₂ := hsum_ge
    have hΨ_eq : Ψ.eval H₂ = φ.eval H₁ := by
      rw [← heval_H₂, eval_congr_ordIso Ψ (univInduceIso H₂),
        eval_congr_ordIso φ (univInduceIso H₂), ← hΨ_acc Finset.univ, hcomp, hΨ_φ Finset.univ]
    have hφ_lt : φ.eval H₁ < (M_bound + 1 : ℚ) := by
      rw [eval_congr_ordIso φ (univInduceIso H₁)]
      exact hlt_bound Finset.univ
    linarith
  · push Not at hnonpure
    let Ψ' : OrderedGraphMotifParam :=
      { terms := Ψ.terms.filter fun t => decide (Nonempty (t.1.2 ↪og H₁))
        pairwise_noniso := by
          have hp := Ψ.pairwise_noniso
          have hsub : ((Ψ.terms.filter fun t => decide (Nonempty (t.1.2 ↪og H₁))).map
              Prod.fst).Sublist (Ψ.terms.map Prod.fst) :=
            (List.filter_sublist).map Prod.fst
          exact hp.sublist hsub }
    have hΨ'_good :
        Ψ'.IsGoodOn (fun p => Nonempty (p.2 ↪og H₁) ∧ IsPureGraph p.2) := by
      refine ⟨fun p hp => ?_, fun t ht => hΨ_good.2 t (List.mem_of_mem_filter ht)⟩
      rw [OrderedGraphMotifParam.mem_supp_iff] at hp
      obtain ⟨t, ht_flt, ht_ne, rfl⟩ := hp
      dsimp only [Ψ'] at ht_flt
      rw [List.mem_filter, decide_eq_true_eq] at ht_flt
      obtain ⟨ht_mem, ht_emb⟩ := ht_flt
      have ht_supp : t.1 ∈ Ψ.supp :=
        (OrderedGraphMotifParam.mem_supp_iff Ψ t.1).mpr ⟨t, ht_mem, ht_ne, rfl⟩
      exact ⟨ht_emb, hnonpure t.1 ht_supp ht_emb⟩
    obtain ⟨W, ⟨fW⟩, hW_pure, hW_ne⟩ := hWit Ψ' hΨ'_good
    have hΨ_agree : Ψ'.eval W.2 = Ψ.eval W.2 := by
      rw [OrderedGraphMotifParam.eval_eq, OrderedGraphMotifParam.eval_eq]
      dsimp only [Ψ']
      clear hΨ'_good hW_ne hW_pure
      induction Ψ.terms with
      | nil => simp
      | cons hd tl ih =>
        rw [List.filter_cons]
        by_cases hcond : Nonempty (hd.1.2 ↪og H₁)
        · simp [hcond, ih]
        · have hzero : orderedIndCount hd.1.2 W.2 = 0 := by
            rw [orderedIndCount_eq_card_emb]
            have : IsEmpty (hd.1.2 ↪og W.2) := ⟨fun e => hcond ⟨e.trans fW⟩⟩
            exact Nat.card_of_isEmpty
          simp [hcond, hzero, ih]
    let f₂ : W.2 ↪og H₂ := fW.trans ιEmb
    let S : Finset (Fin (g₁ * m)) := Finset.univ.image f₂
    have hisoW : W.2 ≃og H₂.induce (S : Set (Fin (g₁ * m))) := finRangeEmbIso f₂
    have heq_W : Ψ.eval W.2 = φ.eval W.2 := by
      calc Ψ.eval W.2 = Ψ.eval (H₂.induce (S : Set (Fin (g₁ * m)))) := eval_congr_ordIso Ψ hisoW
        _ = (M.accCount (graphOracle (inst S)) j : ℚ) := (hΨ_acc S).symm
        _ = φ.eval (inst S) := hcomp j (inst S)
        _ = φ.eval (H₂.induce (S : Set (Fin (g₁ * m)))) := hΨ_φ S
        _ = φ.eval W.2 := eval_congr_ordIso φ hisoW.symm
    exact hW_ne (hΨ_agree.trans heq_W)

/-! ### Main Dichotomy Theorems: Theorem 16 and Theorem 13 -/

/-- **Theorem 16**: A pure ordered graph motif parameter `φ` evaluates in `Pr-#P^•` iff all of its
coefficients are nonnegative integers. -/
theorem theorem_16 (φ : OrderedGraphMotifParam) (hpure : φ.IsPure) :
    (φ.IsNonnegIntValued ∧
      InType2PromiseSharpP (fun j G => evalOrderedNat φ j (graphOracle G))) ↔
      φ.HasNonnegIntCoeffs := by
  constructor
  · rintro ⟨hnat, M, hM⟩
    by_contra hbad
    rw [OrderedGraphMotifParam.hasNonnegIntCoeffs_iff] at hbad
    push Not at hbad
    obtain ⟨j, W, hne⟩ := lemma_24 φ hpure (by simpa using hbad) M
    obtain ⟨n, hn⟩ := hnat j W
    have heval : evalOrderedNat φ j (graphOracle W) = n := by
      rw [evalOrderedNat_eq, graphOfOracle_graphOracle, hn]
      simp
    have hM_jW := hM j W
    dsimp only at hM_jW
    rw [heval] at hM_jW
    apply hne
    rw [hM_jW, hn]
  · intro hnonneg
    refine ⟨fun k G => ?_, (lemma_12_ordered φ hnonneg).toPromise⟩
    have haux : ∀ L : List (FinGraph × ℚ), (∀ t ∈ L, ∃ n : ℕ, t.2 = n) →
        ∃ n : ℕ, (L.map fun t => t.2 * (orderedIndCount t.1.2 G : ℚ)).sum = n := by
      intro L hL
      induction L with
      | nil => exact ⟨0, by simp⟩
      | cons hd tl ih =>
        obtain ⟨c, hc⟩ := hL hd List.mem_cons_self
        obtain ⟨r, hr⟩ := ih fun t ht => hL t (List.mem_cons_of_mem hd ht)
        refine ⟨c * orderedIndCount hd.1.2 G + r, ?_⟩
        simp only [List.map_cons, List.sum_cons, hc, hr]
        push_cast
        rfl
    exact haux φ.terms hnonneg

/-- **Theorem 13 (Promise form)**: A pure unordered graph motif parameter `φ` evaluates in
`Pr-#P^•` iff all of its coefficients are nonnegative integers. -/
theorem theorem_13_promise (φ : GraphMotifParam) (hpure : φ.IsPure) :
    (φ.IsNonnegIntValued ∧
      InType2PromiseSharpP (fun j G => evalUnorderedNat φ j (graphOracle G))) ↔
      φ.HasNonnegIntCoeffs := by
  classical
  constructor
  · rintro ⟨hnat, M, hM⟩
    have hM' : ∀ (j : ℕ) (G : SimpleGraph (Fin j)),
        (M.accCount (graphOracle G) j : ℚ) = φ.toOrdered.eval G := by
      intro j G
      obtain ⟨n, hn⟩ := hnat j G
      have heval : evalUnorderedNat φ j (graphOracle G) = n := by
        rw [evalUnorderedNat_eq, graphOfOracle_graphOracle, hn]
        simp
      have hM_jG := hM j G
      dsimp only at hM_jG
      rw [heval] at hM_jG
      rw [hM_jG, φ.toOrdered_eval, hn]
    have hord_nat : φ.toOrdered.IsNonnegIntValued := fun k G => by
      obtain ⟨n, hn⟩ := hnat k G
      exact ⟨n, by rw [φ.toOrdered_eval, hn]⟩
    have hord_prom : InType2PromiseSharpP
        (fun j G => evalOrderedNat φ.toOrdered j (graphOracle G)) := by
      refine ⟨M, fun j G => ?_⟩
      dsimp only
      rw [evalOrderedNat_eq, graphOfOracle_graphOracle]
      have hq := hM' j G
      have := congrArg Rat.num hq
      change ((M.accCount (graphOracle G) j : ℤ) : ℚ).num = _ at this
      simpa using congrArg Int.toNat this
    have hord_nonneg :=
      (theorem_16 φ.toOrdered (φ.toOrdered_isPure hpure)).mp ⟨hord_nat, hord_prom⟩
    intro ⟨⟨k, H⟩, α⟩ hmem
    have hH_mem : H ∈ (orderedPatternsIso H).toList := by
      rw [Finset.mem_toList, mem_orderedPatternsIso_iff]
      exact ⟨SimpleGraph.Iso.refl⟩
    exact hord_nonneg (⟨k, H⟩, α) (by
      simp only [GraphMotifParam.toOrdered_terms, List.mem_flatMap, List.mem_map]
      exact ⟨(⟨k, H⟩, α), hmem, H, hH_mem, rfl⟩)
  · intro hnonneg
    refine ⟨fun k G => ?_, (lemma_12_unordered φ hnonneg).toPromise⟩
    obtain ⟨n, hn⟩ := (theorem_16 φ.toOrdered (φ.toOrdered_isPure hpure)).mpr
      (by
        intro t ht
        simp only [GraphMotifParam.toOrdered_terms, List.mem_flatMap, List.mem_map] at ht
        obtain ⟨⟨p, α⟩, hmem, F, _, rfl⟩ := ht
        exact hnonneg (p, α) hmem) |>.1 k G
    exact ⟨n, by rw [← φ.toOrdered_eval, hn]⟩

/-- **Theorem 13**: A pure graph motif parameter `φ` evaluates in `#P^•` (i.e., is combinatorially
interpretable) iff all of its coefficients are nonnegative integers. -/
theorem theorem_13 (φ : GraphMotifParam) (hpure : φ.IsPure) :
    (φ.IsNonnegIntValued ∧ InType2SharpP (evalUnorderedNat φ)) ↔
      φ.HasNonnegIntCoeffs := by
  constructor
  · rintro ⟨hnat, hsharp⟩
    exact (theorem_13_promise φ hpure).mp ⟨hnat, hsharp.toPromise⟩
  · intro hnonneg
    refine ⟨(theorem_13_promise φ hpure).mpr hnonneg |>.1, lemma_12_unordered φ hnonneg⟩

/-! ### Non-vacuity and concrete witness verifications -/

/-- Concrete pure graph motif parameter `φ₊(G) = #Ind(K₂ → G)` is nonnegative integer-valued and
lies in `#P^•`. -/
theorem witness_pure_pos_in_sharpP :
    let K2 : FinGraph := ⟨2, (⊤ : SimpleGraph (Fin 2))⟩
    let φ : GraphMotifParam :=
      { terms := [(K2, 1)]
        pairwise_noniso := by simp }
    φ.IsPure ∧ φ.HasNonnegIntCoeffs ∧ φ.IsNonnegIntValued ∧ InType2SharpP (evalUnorderedNat φ) := by
  intro K2 φ
  have hpure : φ.IsPure := by
    intro p hp
    rw [GraphMotifParam.mem_supp_iff] at hp
    obtain ⟨t, ht_mem, _, rfl⟩ := hp
    simp only [φ, List.mem_singleton] at ht_mem
    subst ht_mem
    intro v
    fin_cases v <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]
  have hnonneg : φ.HasNonnegIntCoeffs := by
    intro t ht
    simp only [φ, List.mem_singleton] at ht
    subst ht
    exact ⟨1, rfl⟩
  have hmain := (theorem_13 φ hpure).mpr hnonneg
  exact ⟨hpure, hnonneg, hmain.1, hmain.2⟩

/-- Concrete bad pure graph motif parameter `φ₋(G) = #Ind(K₂ → G) - #Ind(K₃ → G)` has no isolated
vertex patterns, fails `HasNonnegIntCoeffs`, and therefore is outside `#P^•` and `Pr-#P^•`. -/
theorem witness_pure_neg_not_in_sharpP :
    let K2 : FinGraph := ⟨2, (⊤ : SimpleGraph (Fin 2))⟩
    let K3 : FinGraph := ⟨3, (⊤ : SimpleGraph (Fin 3))⟩
    let φ : GraphMotifParam :=
      { terms := [(K2, 1), (K3, -1)]
        pairwise_noniso := List.Pairwise.cons (fun q hq => by
          rcases List.mem_singleton.mp hq with rfl
          exact ⟨fun e => by
            have := Fintype.card_congr e.toEquiv
            simp [K2, K3] at this⟩) (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil) }
    φ.IsPure ∧ ¬ φ.HasNonnegIntCoeffs ∧
      ¬ (φ.IsNonnegIntValued ∧ InType2SharpP (evalUnorderedNat φ)) := by
  intro K2 K3 φ
  have hpure : φ.IsPure := by
    intro p hp
    rw [GraphMotifParam.mem_supp_iff] at hp
    obtain ⟨t, ht_mem, _, rfl⟩ := hp
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at ht_mem
    rcases ht_mem with rfl | rfl <;> intro v
    · fin_cases v <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]
    · fin_cases v <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
  have hnot_nonneg : ¬ φ.HasNonnegIntCoeffs := by
    intro h
    obtain ⟨n, hn⟩ := h (K3, -1) (by simp [φ])
    have : (-1 : ℚ) = (n : ℚ) := hn
    linarith [Nat.cast_nonneg (α := ℚ) n]
  exact ⟨hpure, hnot_nonneg, fun h => hnot_nonneg ((theorem_13 φ hpure).mp h)⟩

end Papers.lipics_mfcs_2025_23
