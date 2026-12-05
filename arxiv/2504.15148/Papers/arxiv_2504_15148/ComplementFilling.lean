module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v$ into $1$-factors and odd $n$-star factors",
   arXiv:2504.15148, https://arxiv.org/abs/2504.15148v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15148.Defs

import PaperLib.Combinatorics.SimpleGraph.CycleDecomposition
import Mathlib.Tactic.Ring

/-!
# Difference-Zero and Inner-Clique $1$-Factor Decompositions

Explicit $1$-factorizations of the complement graph
$\overline{H} = J(K_{V(n + 1)}) \cup \bigcup_{x \in V} K_{n + 1}^x$ on
$V \times \mathbb{Z}_{n + 1}$ into $m + (n - 1)$ edge-disjoint $1$-factors when $m = |V|$ and $n$
are both odd, and into $m + n - 1$ edge-disjoint $1$-factors when $m > 0$ is even and $n$ is odd,
yielding $(K_2, K_{1, n})$-uniformly resolvable decompositions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_15148.oddFilling`, `Papers.arxiv_2504_15148.oddFilling_fin`:
  existence of $(K_2, K_{1, n})\text{-}\mathrm{URD}(\overline{H}; m + (n - 1), 0)$ for odd $m$ and
  odd $n$.
- `Papers.arxiv_2504_15148.evenFilling`, `Papers.arxiv_2504_15148.evenFilling_fin`:
  existence of $(K_2, K_{1, n})\text{-}\mathrm{URD}(\overline{H}; m + n - 1, 0)$ for positive even
  $m$ and odd $n$.

## Source correspondence

- Section 4, Lemma 4.1 (`\label{oddfilling}`, lines 466--483) and Lemma 4.2
  (`\label{evenfilling}`, lines 491--502) of `main.tex`
  (`arXiv:2504.15148v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15148

open SimpleGraph

/-! ### Transport and Lifting of $1$-Factors -/

private def complementHGraphCongr {V V' : Type*} (e : V ≃ V') (t : ℕ) :
    complementHGraph V t ≃g complementHGraph V' t where
  toEquiv := Equiv.prodCongr e (Equiv.refl (ZMod t))
  map_rel_iff' := by
    intro p q
    simp [complementHGraph_adj, e.injective.eq_iff]

private def fiberLift (V : Type*) {t : ℕ} (G : SimpleGraph (ZMod t)) :
    SimpleGraph (V × ZMod t) where
  Adj p q := p.1 = q.1 ∧ G.Adj p.2 q.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ G.loopless.irrefl _ h2⟩

private theorem fiberLift_adj {V : Type*} {t : ℕ} {G : SimpleGraph (ZMod t)}
    {p q : V × ZMod t} :
    (fiberLift V G).Adj p q ↔ p.1 = q.1 ∧ G.Adj p.2 q.2 :=
  Iff.rfl

private theorem fiberLift_completeGraph (V : Type*) (t : ℕ) :
    fiberLift V (completeGraph (ZMod t)) = innerCliquesUnion V t := by
  ext p q
  simp [fiberLift_adj, innerCliquesUnion_adj]

private theorem fiberLift_sup (V : Type*) {t : ℕ} (G₁ G₂ : SimpleGraph (ZMod t)) :
    fiberLift V (G₁ ⊔ G₂) = fiberLift V G₁ ⊔ fiberLift V G₂ := by
  ext p q
  simp [fiberLift_adj, and_or_left]

private theorem fiberLift_iSup {ι : Type*} (V : Type*) {t : ℕ}
    (G : ι → SimpleGraph (ZMod t)) :
    fiberLift V (⨆ i, G i) = ⨆ i, fiberLift V (G i) := by
  ext p q
  simp [fiberLift_adj, SimpleGraph.iSup_adj]

private theorem fiberLift_disjoint {V : Type*} {t : ℕ} {G₁ G₂ : SimpleGraph (ZMod t)}
    (hd : Disjoint G₁ G₂) : Disjoint (fiberLift V G₁) (fiberLift V G₂) := by
  rw [SimpleGraph.disjoint_left] at hd ⊢
  exact fun p q h₁ h₂ ↦ hd p.2 q.2 (fiberLift_adj.mp h₁).2 (fiberLift_adj.mp h₂).2

private theorem zeroDiffGraph_isKFactor {V : Type*} {t k : ℕ} {G F : SimpleGraph V}
    (hF : G.IsKFactor F k) : (zeroDiffGraph G t).IsKFactor (zeroDiffGraph F t) k := by
  refine ⟨zeroDiffGraph_mono hF.le, fun p ↦ ?_⟩
  have hns : (zeroDiffGraph F t).neighborSet p = (fun y ↦ (y, p.2)) '' F.neighborSet p.1 := by
    ext q
    simp only [mem_neighborSet, zeroDiffGraph_adj, Set.mem_image, Prod.ext_iff]
    exact ⟨fun ⟨hadj, heq⟩ ↦ ⟨q.1, hadj, rfl, heq⟩,
      fun ⟨y, hadj, hy, hp2⟩ ↦ ⟨hy ▸ hadj, hp2⟩⟩
  rw [hns, (Prod.mk_left_injective p.2).encard_image, hF.encard_neighborSet]

private theorem zeroDiffGraph_isKFactorable {V : Type*} {t k r : ℕ} {G : SimpleGraph V}
    (h : G.IsKFactorable k r) : (zeroDiffGraph G t).IsKFactorable k r := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun i ↦ zeroDiffGraph (F i) t, fun i ↦ zeroDiffGraph_isKFactor (hF.isKFactor i),
    fun i j hij ↦ zeroDiffGraph_disjoint_of_disjoint (hF.pairwise_disjoint hij), ?_⟩
  rw [← zeroDiffGraph_iSup, hF.iSup_eq]

private theorem fiberLift_isKFactor (V : Type*) {t k : ℕ} {G F : SimpleGraph (ZMod t)}
    (hF : G.IsKFactor F k) : (fiberLift V G).IsKFactor (fiberLift V F) k := by
  refine ⟨fun _ _ hpq ↦ ⟨hpq.1, hF.le hpq.2⟩, fun p ↦ ?_⟩
  have hns : (fiberLift V F).neighborSet p = (fun j ↦ (p.1, j)) '' F.neighborSet p.2 := by
    ext q
    simp only [mem_neighborSet, fiberLift_adj, Set.mem_image, Prod.ext_iff]
    exact ⟨fun ⟨heq, hadj⟩ ↦ ⟨q.2, hadj, heq, rfl⟩,
      fun ⟨j, hadj, hp1, hj⟩ ↦ ⟨hp1, hj ▸ hadj⟩⟩
  rw [hns, (Prod.mk_right_injective p.1).encard_image, hF.encard_neighborSet]

private theorem fiberLift_isKFactorable (V : Type*) {t k r : ℕ} {G : SimpleGraph (ZMod t)}
    (h : G.IsKFactorable k r) : (fiberLift V G).IsKFactorable k r := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun i ↦ fiberLift V (F i), fun i ↦ fiberLift_isKFactor V (hF.isKFactor i),
    fun i j hij ↦ fiberLift_disjoint (hF.pairwise_disjoint hij), ?_⟩
  rw [← fiberLift_iSup, hF.iSup_eq]

/-! ### Odd-$m$ Mixed $1$-Factors ($A_x \cup B_x$) and Complement Decomposition -/

private def adjPairPartner (n : ℕ) (i : ZMod (n + 1)) : ZMod (n + 1) :=
  if Even i.val then i + 1 else i - 1

private theorem val_add_one_of_even {n : ℕ} (hn : Odd n) {i : ZMod (n + 1)}
    (he : Even i.val) : (i + 1).val = i.val + 1 := by
  have hi_lt : i.val < n + 1 := ZMod.val_lt i
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := hn
  have hsucc_lt : i.val + 1 < n + 1 := by omega
  have hi_cast : ((i.val + 1 : ℕ) : ZMod (n + 1)) = i + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [← hi_cast, ZMod.val_natCast, Nat.mod_eq_of_lt hsucc_lt]

private theorem pos_val_of_not_even {n : ℕ} {i : ZMod (n + 1)} (ho : ¬ Even i.val) :
    1 ≤ i.val := by
  by_contra h0
  have hzero : i.val = 0 := by omega
  exact ho (hzero ▸ Even.zero)

private theorem val_sub_one_of_not_even {n : ℕ} {i : ZMod (n + 1)}
    (ho : ¬ Even i.val) : (i - 1).val = i.val - 1 := by
  have hi_lt : i.val < n + 1 := ZMod.val_lt i
  have hi_pos : 1 ≤ i.val := pos_val_of_not_even ho
  have hi_cast : ((i.val - 1 : ℕ) : ZMod (n + 1)) = i - 1 := by
    apply eq_sub_of_add_eq
    calc
      ((i.val - 1 : ℕ) : ZMod (n + 1)) + 1 = ((i.val - 1 + 1 : ℕ) : ZMod (n + 1)) := by
        push_cast; ring
      _ = ((i.val : ℕ) : ZMod (n + 1)) := by rw [Nat.sub_add_cancel hi_pos]
      _ = i := ZMod.natCast_zmod_val i
  rw [← hi_cast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem isOneFactor_adjPairPartner {n : ℕ} (hn : Odd n) :
    (completeGraph (ZMod (n + 1))).IsOneFactor (adjPairPartner n) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [adjPairPartner]
    by_cases he : Even i.val
    · have hne : ¬ Even (i + 1).val := by
        rw [val_add_one_of_even hn he]
        intro he1
        obtain ⟨a, ha⟩ := he
        obtain ⟨b, hb⟩ := he1
        omega
      simp [he, hne]
    · have he' : Even (i - 1).val := by
        rw [val_sub_one_of_not_even he]
        obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp he
        exact ⟨a, by omega⟩
      simp [he, he']
  · simp only [completeGraph_eq_top, top_adj, ne_eq, adjPairPartner]
    by_cases he : Even i.val
    · simp only [he, ↓reduceIte]
      intro h
      have hval := congrArg ZMod.val h
      rw [val_add_one_of_even hn he] at hval
      omega
    · simp only [he, ↓reduceIte]
      intro h
      have hi_pos : 1 ≤ i.val := pos_val_of_not_even he
      have hval := congrArg ZMod.val h
      rw [val_sub_one_of_not_even he] at hval
      omega

private theorem zmod_exists_inv_two {m : ℕ} (hm : Odd m) : ∃ u : ZMod m, u * 2 = 1 := by
  obtain ⟨k, hk⟩ := hm
  refine ⟨((k + 1 : ℕ) : ZMod m), ?_⟩
  calc
    ((k + 1 : ℕ) : ZMod m) * 2 = ((2 * k + 1 : ℕ) : ZMod m) + 1 := by push_cast; ring
    _ = ((m : ℕ) : ZMod m) + 1 := by rw [← hk]
    _ = 1 := by rw [ZMod.natCast_self, zero_add]

private theorem zmod_exists_half {m : ℕ} (hm : Odd m) (s : ZMod m) :
    ∃ x : ZMod m, 2 * x = s := by
  obtain ⟨u, hu⟩ := zmod_exists_inv_two hm
  exact ⟨u * s, by rw [← mul_assoc, mul_comm 2 u, hu, one_mul]⟩

private theorem zmod_two_mul_cancel {m : ℕ} (hm : Odd m) {a b : ZMod m}
    (h : 2 * a = 2 * b) : a = b := by
  obtain ⟨u, hu⟩ := zmod_exists_inv_two hm
  calc
    a = (u * 2) * a := by rw [hu, one_mul]
    _ = u * (2 * b) := by rw [mul_assoc, h]
    _ = b := by rw [← mul_assoc, hu, one_mul]

private def oddMixPartner (m n : ℕ) (x : ZMod m) (p : ZMod m × ZMod (n + 1)) :
    ZMod m × ZMod (n + 1) :=
  if p.1 = x then (x, adjPairPartner n p.2) else (2 * x - p.1, p.2)

private theorem isOneFactor_oddMixPartner {m n : ℕ} (hm : Odd m) (hn : Odd n) (x : ZMod m) :
    let R₀ := (isOneFactor_adjPairPartner hn).toSimpleGraph
    (zeroDiffGraph (completeGraph (ZMod m)) (n + 1) ⊔ fiberLift (ZMod m) R₀).IsOneFactor
      (oddMixPartner m n x) := by
  dsimp only
  have hR₀ := isOneFactor_adjPairPartner hn
  refine ⟨fun ⟨y, i⟩ ↦ ?_, fun ⟨y, i⟩ ↦ ?_⟩
  · dsimp only [oddMixPartner]
    by_cases hy : y = x
    · subst hy
      simp [hR₀.apply_apply i]
    · have hne : 2 * x - y ≠ x := fun h ↦
        hy (by calc y = 2 * x - (2 * x - y) := by ring
          _ = 2 * x - x := by rw [h]
          _ = x := by ring)
      simp only [hy, ↓reduceIte, hne]
      ext <;> simp
  · rw [sup_adj, zeroDiffGraph_adj, fiberLift_adj, hR₀.toSimpleGraph_adj]
    dsimp only [oddMixPartner]
    by_cases hy : y = x
    · subst hy
      simp
    · simp only [hy, ↓reduceIte, completeGraph_eq_top, top_adj, ne_eq, and_true]
      refine Or.inl fun h ↦ hy ?_
      exact zmod_two_mul_cancel hm ((two_mul y).trans ((congrArg (· + y) h).trans
        (sub_add_cancel _ _)))

private theorem pairwise_disjoint_oddMixGraph {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    Pairwise (fun x₁ x₂ : ZMod m ↦
      Disjoint (isOneFactor_oddMixPartner hm hn x₁).toSimpleGraph
        (isOneFactor_oddMixPartner hm hn x₂).toSimpleGraph) := by
  intro x₁ x₂ hx
  rw [SimpleGraph.disjoint_left]
  intro p q h₁ h₂
  rw [(isOneFactor_oddMixPartner hm hn x₁).toSimpleGraph_adj] at h₁
  rw [(isOneFactor_oddMixPartner hm hn x₂).toSimpleGraph_adj] at h₂
  have heq : oddMixPartner m n x₁ p = oddMixPartner m n x₂ p := h₁.trans h₂.symm
  have hR₀_ne : adjPairPartner n p.2 ≠ p.2 := (isOneFactor_adjPairPartner hn).ne p.2
  dsimp only [oddMixPartner] at heq
  split_ifs at heq with hp₁ hp₂
  · exact hx (hp₁.symm.trans hp₂)
  · exact hR₀_ne (Prod.mk.inj heq).2
  · exact hR₀_ne (Prod.mk.inj heq).2.symm
  · exact hx (zmod_two_mul_cancel hm (sub_left_inj.mp (Prod.mk.inj heq).1))

private theorem iSup_oddMixGraph_eq {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    (⨆ x : ZMod m, (isOneFactor_oddMixPartner hm hn x).toSimpleGraph) =
      zeroDiffGraph (completeGraph (ZMod m)) (n + 1) ⊔
        fiberLift (ZMod m) (isOneFactor_adjPairPartner hn).toSimpleGraph := by
  ext p q
  simp only [SimpleGraph.iSup_adj, (isOneFactor_oddMixPartner hm hn _).toSimpleGraph_adj,
    sup_adj, zeroDiffGraph_adj, completeGraph_eq_top, top_adj, ne_eq, fiberLift_adj,
    (isOneFactor_adjPairPartner hn).toSimpleGraph_adj]
  constructor
  · rintro ⟨x, rfl⟩
    dsimp only [oddMixPartner]
    by_cases hp : p.1 = x
    · simp [hp]
    · simp only [hp, ↓reduceIte, and_true]
      refine Or.inl fun h ↦ hp ?_
      exact zmod_two_mul_cancel hm ((two_mul p.1).trans ((congrArg (· + p.1) h).trans
        (sub_add_cancel _ _)))
  · rintro (⟨hne, heq2⟩ | ⟨heq1, hadj⟩)
    · obtain ⟨x, hx⟩ := zmod_exists_half hm (p.1 + q.1)
      have hsub : 2 * x - p.1 = q.1 := by rw [hx]; ring
      have hp : p.1 ≠ x := fun hpx ↦ hne (by rw [← hsub, hpx]; ring)
      refine ⟨x, ?_⟩
      simp only [oddMixPartner, hp, ↓reduceIte]
      exact Prod.ext hsub heq2
    · refine ⟨p.1, ?_⟩
      simp only [oddMixPartner, ↓reduceIte]
      exact Prod.ext heq1 hadj

/-- When `V` has odd cardinality `m` and `n` is odd, `complementHGraph V (n + 1)` admits a
`(K₂, K_{1, n})`-uniformly resolvable decomposition into `m + (n - 1)` `1`-factors and `0` star
factors. -/
theorem oddFilling {V : Type*} [Fintype V] {m n : ℕ}
    (hcard : Fintype.card V = m) (hm_odd : Odd m) (hn_odd : Odd n) :
    HasURD (complementHGraph V (n + 1)) k2Graph (starK1n n) (m + (n - 1)) 0 := by
  have hm_ne : NeZero m := ⟨by obtain ⟨_, rfl⟩ := hm_odd; omega⟩
  let eV : ZMod m ≃ V := Fintype.equivOfCardEq (by rw [ZMod.card, hcard])
  rw [← HasURD.congr (complementHGraphCongr eV (n + 1))]
  let R₀ := (isOneFactor_adjPairPartner hn_odd).toSimpleGraph
  have hR₀_factor : (completeGraph (ZMod (n + 1))).IsKFactor R₀ 1 :=
    (isOneFactor_adjPairPartner hn_odd).isKFactor_toSimpleGraph
  let G₁ := zeroDiffGraph (completeGraph (ZMod m)) (n + 1) ⊔ fiberLift (ZMod m) R₀
  let G₂ := fiberLift (ZMod m) (completeGraph (ZMod (n + 1)) \ R₀)
  have hG₁_urd : HasURD G₁ k2Graph (starK1n n) m 0 := by
    rw [hasURD_k2Graph_zero_right_iff]
    let eFin : Fin m ≃ ZMod m := Fintype.equivOfCardEq (by simp)
    refine ⟨fun j ↦ (isOneFactor_oddMixPartner hm_odd hn_odd (eFin j)).toSimpleGraph,
      fun j ↦ (isOneFactor_oddMixPartner hm_odd hn_odd (eFin j)).isKFactor_toSimpleGraph,
      fun j₁ j₂ hj ↦ pairwise_disjoint_oddMixGraph hm_odd hn_odd (eFin.injective.ne hj), ?_⟩
    exact (eFin.iSup_comp
      (g := fun x ↦ (isOneFactor_oddMixPartner hm_odd hn_odd x).toSimpleGraph)).trans
      (iSup_oddMixGraph_eq hm_odd hn_odd)
  have hG₂_urd : HasURD G₂ k2Graph (starK1n n) (n - 1) 0 := by
    rw [hasURD_k2Graph_zero_right_iff]
    have hsdiff := completeGraph_sdiff_isKFactorable_one hR₀_factor
    rw [ZMod.card] at hsdiff
    have hsub : n + 1 - 2 = n - 1 := by omega
    rw [hsub] at hsdiff
    exact fiberLift_isKFactorable (ZMod m) hsdiff
  have hdisj : Disjoint G₁ G₂ := by
    rw [SimpleGraph.disjoint_left]
    intro p q h₁ h₂
    obtain ⟨hpq1, _, hnotR₀⟩ :=
      (fiberLift_adj.mp h₂ : p.1 = q.1 ∧ (completeGraph (ZMod (n + 1)) \ R₀).Adj p.2 q.2)
    rw [sup_adj] at h₁
    rcases h₁ with hz | hf
    · exact (zeroDiffGraph_adj.mp hz).1 hpq1
    · exact hnotR₀ (fiberLift_adj.mp hf).2
  have hsup : G₁ ⊔ G₂ = complementHGraph (ZMod m) (n + 1) := by
    have hR₀_sup : R₀ ⊔ (completeGraph (ZMod (n + 1)) \ R₀) = completeGraph (ZMod (n + 1)) := by
      ext i j
      simp only [sup_adj, sdiff_adj]
      by_cases hij : R₀.Adj i j
      · simp [hij, hR₀_factor.le hij]
      · simp [hij]
    calc
      G₁ ⊔ G₂ = zeroDiffGraph (completeGraph (ZMod m)) (n + 1) ⊔
          (fiberLift (ZMod m) R₀ ⊔ fiberLift (ZMod m) (completeGraph (ZMod (n + 1)) \ R₀)) :=
        sup_assoc _ _ _
      _ = zeroDiffGraph (completeGraph (ZMod m)) (n + 1) ⊔
          fiberLift (ZMod m) (completeGraph (ZMod (n + 1))) := by
        rw [← fiberLift_sup, hR₀_sup]
      _ = complementHGraph (ZMod m) (n + 1) := by
        rw [fiberLift_completeGraph, complementHGraph_eq_sup]
  rw [← hsup]
  exact (HasURD.sup_of_disjoint hdisj hG₁_urd hG₂_urd).cast_counts rfl rfl

/-- Specialization of `oddFilling` to `V = Fin m` for odd `m` and odd `n`. -/
theorem oddFilling_fin {m n : ℕ} (hm_odd : Odd m) (hn_odd : Odd n) :
    HasURD (complementHGraph (Fin m) (n + 1)) k2Graph (starK1n n) (m + (n - 1)) 0 :=
  oddFilling (Fintype.card_fin m) hm_odd hn_odd

/-! ### Even-$m$ Complement $1$-Factorization -/

/-- When `V` has positive even cardinality `m` and `n` is odd, `complementHGraph V (n + 1)` admits
a `(K₂, K_{1, n})`-uniformly resolvable decomposition into `m + n - 1` `1`-factors and `0` star
factors. -/
theorem evenFilling {V : Type*} [Fintype V] {m n : ℕ}
    (hcard : Fintype.card V = m) (hm_even : Even m) (hm_pos : 0 < m) (hn_odd : Odd n) :
    HasURD (complementHGraph V (n + 1)) k2Graph (starK1n n) (m + n - 1) 0 := by
  have hV_even : Even (Fintype.card V) := hcard ▸ hm_even
  obtain ⟨FV, hFV⟩ := exists_isKFactorization_top_of_even_card (V := V) hV_even
  have hK_V : (completeGraph V).IsKFactorable 1 (m - 1) := by
    have hfac : (completeGraph V).IsKFactorable 1 (Fintype.card V - 1) := ⟨FV, hFV⟩
    exact hcard ▸ hfac
  have hzero_urd :
      HasURD (zeroDiffGraph (completeGraph V) (n + 1)) k2Graph (starK1n n) (m - 1) 0 :=
    hasURD_k2Graph_zero_right_iff.mpr (zeroDiffGraph_isKFactorable hK_V)
  have hn1_even : Even (Fintype.card (ZMod (n + 1))) := by
    rw [ZMod.card]
    obtain ⟨k, rfl⟩ := hn_odd
    exact ⟨k + 1, by omega⟩
  obtain ⟨FZ, hFZ⟩ := exists_isKFactorization_top_of_even_card (V := ZMod (n + 1)) hn1_even
  have hK_Z : (completeGraph (ZMod (n + 1))).IsKFactorable 1 n := by
    have hfac : (completeGraph (ZMod (n + 1))).IsKFactorable 1
        (Fintype.card (ZMod (n + 1)) - 1) := ⟨FZ, hFZ⟩
    simpa [ZMod.card] using hfac
  have hinner_urd :
      HasURD (innerCliquesUnion V (n + 1)) k2Graph (starK1n n) n 0 := by
    rw [hasURD_k2Graph_zero_right_iff, ← fiberLift_completeGraph]
    exact fiberLift_isKFactorable V hK_Z
  rw [complementHGraph_eq_sup]
  exact (HasURD.sup_of_disjoint disjoint_zeroDiffGraph_innerCliquesUnion
    hzero_urd hinner_urd).cast_counts (by omega) rfl

/-- Specialization of `evenFilling` to `V = Fin m` for positive even `m` and odd `n`. -/
theorem evenFilling_fin {m n : ℕ} (hm_even : Even m) (hm_pos : 0 < m) (hn_odd : Odd n) :
    HasURD (complementHGraph (Fin m) (n + 1)) k2Graph (starK1n n) (m + n - 1) 0 :=
  evenFilling (Fintype.card_fin m) hm_even hm_pos hn_odd

end Papers.arxiv_2504_15148
