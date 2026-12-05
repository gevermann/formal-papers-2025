module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2502_14813.MarkedFraisseBasic
import Mathlib.Data.Nat.Nth

/-!
# Existence and Uniqueness of Marked Fraïssé Limits

Formalizes Theorem 2.4 of Katrin Tent, *On
universal-homogeneous hyperbolic graphs and spaces and their isometry groups* (`arXiv:2502.14813`),
proving one-step extension, back-and-forth uniqueness and partial-isomorphism extension, and
direct-colimit existence of marked Fraïssé limits.

## Main declarations

- `MarkedMetricIso.compEmb`
- `IsMarkedFraisseLimit`, `IsMarkedFraisseLimit.of_finite_distinguished`
- `IsMarkedFraisseLimit.exists_emb_extending`, `IsMarkedFraisseLimit.countable_of_countable`,
  `IsMarkedFraisseLimit.countable_of_finite`
- `exists_iso_extending_of_oneStep`, `IsMarkedFraisseLimit.exists_iso_extending`,
  `IsMarkedFraisseLimit.nonempty_iso`
- `IsMarkedFraisse.exists_limit`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{thm:generalized Fraisse}`.

## Formalization Notes

See `README.md#formalization-notes` and `MarkedFraisseSharpness.lean` regarding countable
automorphism-orbit quotients of marked embeddings when structures are infinite.
-/

@[expose] public section

open Function Set

namespace Papers.arxiv_2502_14813

universe u

/-! ### Auxiliary Morphism Combinators -/

/-- Postcompose a marked metric embedding `e : M → N` with a marked metric isomorphism
`φ : N ≃ P`, without requiring `Set.univ ∈ N.distinguished`. -/
def MarkedMetricIso.compEmb {M N P : MarkedMetricSpace.{u}} (φ : MarkedMetricIso N P)
    (e : MarkedMetricEmb M N) : MarkedMetricEmb M P where
  toFun := φ ∘ e
  isometry' := φ.isometry.comp e.isometry
  range_mem := by
    rw [Set.range_comp, φ.image_mem_distinguished_iff]
    exact e.range_mem_distinguished
  image_mem_iff S := by
    rw [Set.image_comp, φ.image_mem_distinguished_iff, e.image_mem_distinguished_iff]

@[simp, grind =]
lemma MarkedMetricIso.compEmb_apply {M N P : MarkedMetricSpace.{u}} (φ : MarkedMetricIso N P)
    (e : MarkedMetricEmb M N) (x : M) : φ.compEmb e x = φ (e x) := rfl

private def restrictSubEmb (M : MarkedMetricSpace.{u}) {S T : Set M}
    (hS : S ∈ M.distinguished) (hT : T ∈ M.distinguished) (hST : S ⊆ T) :
    MarkedMetricEmb (M.restrict S hS) (M.restrict T hT) where
  toFun x := ⟨x.1, hST x.2⟩
  isometry' := Isometry.of_dist_eq fun _ _ ↦ rfl
  range_mem := by
    change ((↑) : T → M) '' Set.range (fun x : S ↦ (⟨x.1, hST x.2⟩ : T)) ∈ M.distinguished
    have hImg : ((↑) : T → M) '' Set.range (fun x : S ↦ (⟨x.1, hST x.2⟩ : T)) = S := by
      ext z; constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact x.2
      · intro hz; exact ⟨⟨z, hST hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
    rwa [hImg]
  image_mem_iff U := by
    change (((↑) : T → M) '' ((fun x : S ↦ (⟨x.1, hST x.2⟩ : T)) '' U) ∈ M.distinguished) ↔
      ((↑) : S → M) '' U ∈ M.distinguished
    have hImg : ((↑) : T → M) '' ((fun x : S ↦ (⟨x.1, hST x.2⟩ : T)) '' U) =
        ((↑) : S → M) '' U := by
      ext z; simp only [Set.mem_image]; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x.1, hST x.2⟩, ⟨x, hx, rfl⟩, rfl⟩
    rw [hImg]

/-! ### Marked Fraïssé Limits -/

/-- A marked metric space `M` is a marked Fraïssé limit of a class `C` if:
- every distinguished restriction of `M` is isomorphic to a member of `C` (`age`);
- `M` admits a monotone distinguished chain exhausting both `Set.univ` and `M.distinguished`
  (`cofinal`);
- every member of `C` embeds into `M` (`universal`);
- every isomorphism between distinguished restrictions of `M` extends to an automorphism of `M`
  (`homogeneous`). -/
structure IsMarkedFraisseLimit (C : Set MarkedMetricSpace.{u})
    (M : MarkedMetricSpace.{u}) : Prop where
  /-- Every distinguished restriction of `M` is isomorphic to a member of `C`. -/
  age : ∀ S (hS : S ∈ M.distinguished),
    ∃ A ∈ C, Nonempty (MarkedMetricIso (M.restrict S hS) A)
  /-- There is a monotone chain of distinguished subsets covering `M` and cofinal in
  `M.distinguished`. -/
  cofinal : ∃ chain : ℕ → Set M,
    (∀ n, chain n ∈ M.distinguished) ∧ Monotone chain ∧
    (⋃ n, chain n) = Set.univ ∧ ∀ S ∈ M.distinguished, ∃ n, S ⊆ chain n
  /-- Every member of `C` embeds into `M`. -/
  universal : ∀ A ∈ C, Nonempty (MarkedMetricEmb A M)
  /-- Every isomorphism between distinguished restrictions of `M` extends to `Aut(M)`. -/
  homogeneous : ∀ (S T : Set M) (hS : S ∈ M.distinguished) (hT : T ∈ M.distinguished)
    (f : MarkedMetricIso (M.restrict S hS) (M.restrict T hT)),
    ∃ φ : MarkedMetricIso M M, ∀ s : S, φ s.1 = (f s).1

namespace IsMarkedFraisseLimit

/-- When every distinguished subset of `M` is finite, any monotone distinguished chain with union
`Set.univ` is automatically cofinal in `M.distinguished`. -/
theorem of_finite_distinguished {C : Set MarkedMetricSpace.{u}} {M : MarkedMetricSpace.{u}}
    (hfin : ∀ S ∈ M.distinguished, S.Finite)
    (hage : ∀ S (hS : S ∈ M.distinguished),
      ∃ A ∈ C, Nonempty (MarkedMetricIso (M.restrict S hS) A))
    (hcof : ∃ chain : ℕ → Set M,
      (∀ n, chain n ∈ M.distinguished) ∧ Monotone chain ∧ (⋃ n, chain n) = Set.univ)
    (huniv : ∀ A ∈ C, Nonempty (MarkedMetricEmb A M))
    (hhom : ∀ (S T : Set M) (hS : S ∈ M.distinguished) (hT : T ∈ M.distinguished)
      (f : MarkedMetricIso (M.restrict S hS) (M.restrict T hT)),
      ∃ φ : MarkedMetricIso M M, ∀ s : S, φ s.1 = (f s).1) :
    IsMarkedFraisseLimit C M where
  age := hage
  cofinal := by
    classical
    obtain ⟨chain, hmem, hmono, hunion⟩ := hcof
    refine ⟨chain, hmem, hmono, hunion, fun S hS ↦ ?_⟩
    choose idx hidx using fun x : S ↦ Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x.1)
    have _ : Fintype S := (hfin S hS).fintype
    exact ⟨Finset.univ.sup idx, fun x hx ↦
      hmono (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)⟩
  universal := huniv
  homogeneous := hhom

/-- **One-step extension property**: in a marked Fraïssé limit `M` of `C`, any embedding
`i : M.restrict S hS → B` (`S ∈ M.distinguished`, `B ∈ C`) admits a retraction `k : B → M` with
`k (i s) = s.1` for all `s : S`. -/
theorem exists_emb_extending {C : Set MarkedMetricSpace.{u}} {M : MarkedMetricSpace.{u}}
    (hM : IsMarkedFraisseLimit C M) (S : Set M) (hS : S ∈ M.distinguished)
    (B : MarkedMetricSpace.{u}) (hB : B ∈ C) (i : MarkedMetricEmb (M.restrict S hS) B) :
    ∃ k : MarkedMetricEmb B M, ∀ s : S, k (i s) = s.1 := by
  obtain ⟨e⟩ := hM.universal B hB
  let f := e.comp i
  obtain ⟨φ, hφ⟩ := hM.homogeneous (Set.range f) S f.range_mem_distinguished hS f.toIsoRestrict.symm
  refine ⟨φ.compEmb e, fun s ↦ ?_⟩
  calc φ (e (i s)) = (f.toIsoRestrict.symm (f.toIsoRestrict s)).1 := hφ (f.toIsoRestrict s)
    _ = s.1 := congrArg (fun z : M.restrict S hS ↦ z.1) (f.toIsoRestrict.symm_apply_apply s)

/-- If every member of `C` is countable, then any marked Fraïssé limit of `C` is countable. -/
theorem countable_of_countable {C : Set MarkedMetricSpace.{u}} {M : MarkedMetricSpace.{u}}
    (hM : IsMarkedFraisseLimit C M) (hcnt : ∀ A ∈ C, Countable A) : Countable M := by
  obtain ⟨chain, hmem, -, hunion, -⟩ := hM.cofinal
  have hchain_cnt : ∀ n, (chain n).Countable := fun n ↦ by
    obtain ⟨A, hA, ⟨φ⟩⟩ := hM.age (chain n) (hmem n)
    have _ : Countable A := hcnt A hA
    exact Set.countable_coe_iff.mp (Countable.of_equiv A φ.toIsometryEquiv.toEquiv.symm)
  exact Set.countable_univ_iff.mp (hunion ▸ Set.countable_iUnion hchain_cnt)

/-- If every member of `C` is finite, then any marked Fraïssé limit of `C` is countable. -/
theorem countable_of_finite {C : Set MarkedMetricSpace.{u}} {M : MarkedMetricSpace.{u}}
    (hM : IsMarkedFraisseLimit C M) (hfin : ∀ A ∈ C, Finite A) : Countable M :=
  hM.countable_of_countable fun A hA ↦ by have _ : Finite A := hfin A hA; infer_instance

end IsMarkedFraisseLimit

/-! ### Unified Back-and-Forth Extension and Uniqueness -/

section BackAndForth

private structure PartialMarkedIso (M N : MarkedMetricSpace.{u}) where
  dom : Set M
  dom_mem : dom ∈ M.distinguished
  cod : Set N
  cod_mem : cod ∈ N.distinguished
  iso : MarkedMetricIso (M.restrict dom dom_mem) (N.restrict cod cod_mem)

private def PartialMarkedIso.symm {M N : MarkedMetricSpace.{u}} (p : PartialMarkedIso M N) :
    PartialMarkedIso N M :=
  ⟨p.cod, p.cod_mem, p.dom, p.dom_mem, p.iso.symm⟩

private theorem exists_forward_step {C : Set MarkedMetricSpace.{u}}
    {M N : MarkedMetricSpace.{u}}
    (hAgeM : ∀ S (hS : S ∈ M.distinguished),
      ∃ A ∈ C, Nonempty (MarkedMetricIso (M.restrict S hS) A))
    (hExtN : ∀ (T : Set N) (hT : T ∈ N.distinguished) (B : MarkedMetricSpace.{u}) (_hB : B ∈ C)
      (i : MarkedMetricEmb (N.restrict T hT) B),
      ∃ k : MarkedMetricEmb B N, ∀ t : T, k (i t) = t.1)
    {chainM : ℕ → Set M} (hchainM_mem : ∀ n, chainM n ∈ M.distinguished)
    (hchainM_mono : Monotone chainM)
    (hchainM_cof : ∀ S ∈ M.distinguished, ∃ n, S ⊆ chainM n)
    (p : PartialMarkedIso M N) (m : ℕ) :
    ∃ q : PartialMarkedIso M N,
      p.dom ⊆ q.dom ∧ p.cod ⊆ q.cod ∧ chainM m ⊆ q.dom ∧
      ∀ (x : p.dom) (hsub : x.1 ∈ q.dom), (q.iso ⟨x.1, hsub⟩).1 = (p.iso x).1 := by
  obtain ⟨r, hr⟩ := hchainM_cof p.dom p.dom_mem
  let A' := chainM (max r m); have hA' := hchainM_mem (max r m)
  have hdom_sub : p.dom ⊆ A' := hr.trans (hchainM_mono (le_max_left r m))
  obtain ⟨D, hD, ⟨β⟩⟩ := hAgeM A' hA'
  let ι := restrictSubEmb M p.dom_mem hA' hdom_sub
  let j := (β.toEmb (M.univ_mem_restrict A' hA')).comp
    (ι.comp (p.iso.symm.toEmb (N.univ_mem_restrict p.cod p.cod_mem)))
  obtain ⟨e, he⟩ := hExtN p.cod p.cod_mem D hD j
  let g := e.comp (β.toEmb (M.univ_mem_restrict A' hA'))
  let q : PartialMarkedIso M N := ⟨A', hA', Set.range g, g.range_mem_distinguished, g.toIsoRestrict⟩
  have hagree : ∀ (x : p.dom) (hsub : x.1 ∈ q.dom), (q.iso ⟨x.1, hsub⟩).1 = (p.iso x).1 := by
    intro x _
    have hstep := he (p.iso x)
    have hsymm : p.iso.symm (p.iso x) = x := p.iso.symm_apply_apply x
    change e (β (ι (p.iso.symm (p.iso x)))) = (p.iso x).1 at hstep
    rw [hsymm] at hstep; exact hstep
  exact ⟨q, hdom_sub, fun y hy ↦ ⟨⟨(p.iso.symm ⟨y, hy⟩).1, hdom_sub (p.iso.symm ⟨y, hy⟩).2⟩,
    (hagree _ _).trans (congrArg Subtype.val (p.iso.apply_symm_apply ⟨y, hy⟩))⟩,
    hchainM_mono (le_max_right r m), hagree⟩

private theorem exists_iso_extending_of_oneStep {C : Set MarkedMetricSpace.{u}}
    {M N : MarkedMetricSpace.{u}}
    (hAgeM : ∀ S (hS : S ∈ M.distinguished),
      ∃ A ∈ C, Nonempty (MarkedMetricIso (M.restrict S hS) A))
    (hAgeN : ∀ T (hT : T ∈ N.distinguished),
      ∃ A ∈ C, Nonempty (MarkedMetricIso (N.restrict T hT) A))
    (hCofM : ∃ chain : ℕ → Set M,
      (∀ n, chain n ∈ M.distinguished) ∧ Monotone chain ∧
      (⋃ n, chain n) = Set.univ ∧ ∀ S ∈ M.distinguished, ∃ n, S ⊆ chain n)
    (hCofN : ∃ chain : ℕ → Set N,
      (∀ n, chain n ∈ N.distinguished) ∧ Monotone chain ∧
      (⋃ n, chain n) = Set.univ ∧ ∀ T ∈ N.distinguished, ∃ n, T ⊆ chain n)
    (hExtM : ∀ (S : Set M) (hS : S ∈ M.distinguished) (B : MarkedMetricSpace.{u}) (_hB : B ∈ C)
      (i : MarkedMetricEmb (M.restrict S hS) B),
      ∃ k : MarkedMetricEmb B M, ∀ s : S, k (i s) = s.1)
    (hExtN : ∀ (T : Set N) (hT : T ∈ N.distinguished) (B : MarkedMetricSpace.{u}) (_hB : B ∈ C)
      (i : MarkedMetricEmb (N.restrict T hT) B),
      ∃ k : MarkedMetricEmb B N, ∀ t : T, k (i t) = t.1)
    (S : Set M) (T : Set N) (hS : S ∈ M.distinguished) (hT : T ∈ N.distinguished)
    (f₀ : MarkedMetricIso (M.restrict S hS) (N.restrict T hT)) :
    ∃ φ : MarkedMetricIso M N, ∀ s : S, φ s.1 = (f₀ s).1 := by
  classical
  obtain ⟨chainM, hchainM_mem, hchainM_mono, hchainM_univ, hchainM_cof⟩ := hCofM
  obtain ⟨chainN, hchainN_mem, hchainN_mono, hchainN_univ, hchainN_cof⟩ := hCofN
  let stepPair : ℕ → PartialMarkedIso M N → PartialMarkedIso M N := fun k p ↦
    if k % 2 = 0 then
      (exists_forward_step hAgeM hExtN hchainM_mem hchainM_mono hchainM_cof p (k / 2)).choose
    else
      ((exists_forward_step hAgeN hExtM hchainN_mem hchainN_mono hchainN_cof p.symm
        (k / 2)).choose).symm
  let seq : ℕ → PartialMarkedIso M N := Nat.rec ⟨S, hS, T, hT, f₀⟩ stepPair
  have hstep_dom : ∀ k, (seq k).dom ⊆ (seq (k + 1)).dom := fun k ↦ by
    change (seq k).dom ⊆ (stepPair k (seq k)).dom; dsimp only [stepPair]; split_ifs
    · exact (exists_forward_step hAgeM hExtN hchainM_mem hchainM_mono hchainM_cof
        (seq k) (k / 2)).choose_spec.1
    · exact (exists_forward_step hAgeN hExtM hchainN_mem hchainN_mono hchainN_cof
        (seq k).symm (k / 2)).choose_spec.2.1
  have hstep_agree : ∀ k (x : (seq k).dom) (hx : x.1 ∈ (seq (k + 1)).dom),
      ((seq (k + 1)).iso ⟨x.1, hx⟩).1 = ((seq k).iso x).1 := fun k x ↦ by
    change ∀ hx : x.1 ∈ (stepPair k (seq k)).dom,
      ((stepPair k (seq k)).iso ⟨x.1, hx⟩).1 = ((seq k).iso x).1
    generalize hr : stepPair k (seq k) = r
    by_cases hk : k % 2 = 0
    · have hr' := hr.symm.trans (ite_eq_left hk); subst hr'; intro hx
      exact (exists_forward_step hAgeM hExtN hchainM_mem hchainM_mono hchainM_cof
        (seq k) (k / 2)).choose_spec.2.2.2 x hx
    · have hr' := hr.symm.trans (ite_eq_right hk); subst hr'; intro hx
      let q := (exists_forward_step hAgeN hExtM hchainN_mem hchainN_mono hchainN_cof
        (seq k).symm (k / 2)).choose
      have hspec := (exists_forward_step hAgeN hExtM hchainN_mem hchainN_mono hchainN_cof
        (seq k).symm (k / 2)).choose_spec
      let y := (seq k).iso x; have hyq : y.1 ∈ q.dom := hspec.1 y.2
      have hEq : q.iso ⟨y.1, hyq⟩ = ⟨x.1, hx⟩ := Subtype.ext ((hspec.2.2.2 y hyq).trans
        (congrArg Subtype.val ((seq k).iso.symm_apply_apply x)))
      have hinv := congrArg (fun z : q.dom ↦ z.1) (q.iso.symm_apply_apply ⟨y.1, hyq⟩)
      rwa [hEq] at hinv
  have hdom_mono : Monotone fun k ↦ (seq k).dom := monotone_nat_of_le_succ hstep_dom
  have hagree_le : ∀ {k l : ℕ} (hkl : k ≤ l) (x : (seq k).dom) (hx : x.1 ∈ (seq l).dom),
      ((seq l).iso ⟨x.1, hx⟩).1 = ((seq k).iso x).1 := by
    intro k l hkl; induction l with
    | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkl; exact fun _ _ ↦ rfl
    | succ l ih =>
      intro x hx; rcases Nat.eq_or_lt_of_le hkl with rfl | hlt
      · rfl
      · have hle := Nat.le_of_lt_succ hlt
        exact (hstep_agree l ⟨x.1, hdom_mono hle x.2⟩ hx).trans (ih hle x _)
  have hcoverM : ∀ m, chainM m ⊆ (seq (2 * m + 1)).dom := fun m ↦ by
    change chainM m ⊆ (stepPair (2 * m) (seq (2 * m))).dom; dsimp only [stepPair]
    rw [ite_eq_left (by omega : (2 * m) % 2 = 0), show (2 * m) / 2 = m by omega]
    exact (exists_forward_step hAgeM hExtN hchainM_mem hchainM_mono hchainM_cof
      (seq (2 * m)) m).choose_spec.2.2.1
  have hcoverN : ∀ m, chainN m ⊆ (seq (2 * m + 2)).cod := fun m ↦ by
    change chainN m ⊆ (stepPair (2 * m + 1) (seq (2 * m + 1))).cod; dsimp only [stepPair]
    rw [ite_eq_right (by omega : (2 * m + 1) % 2 ≠ 0), show (2 * m + 1) / 2 = m by omega]
    exact (exists_forward_step hAgeN hExtM hchainN_mem hchainN_mono hchainN_cof
      (seq (2 * m + 1)).symm m).choose_spec.2.2.1
  have hexM : ∀ x : M, ∃ k, x ∈ (seq k).dom := fun x ↦
    let ⟨m, hm⟩ := Set.mem_iUnion.mp (hchainM_univ.symm ▸ Set.mem_univ x); ⟨2 * m + 1, hcoverM m hm⟩
  have hexN : ∀ y : N, ∃ k, y ∈ (seq k).cod := fun y ↦
    let ⟨m, hm⟩ := Set.mem_iUnion.mp (hchainN_univ.symm ▸ Set.mem_univ y); ⟨2 * m + 2, hcoverN m hm⟩
  let fFun : M → N := fun x ↦ ((seq (hexM x).choose).iso ⟨x, (hexM x).choose_spec⟩).1
  let gFun : N → M := fun y ↦ ((seq (hexN y).choose).iso.symm ⟨y, (hexN y).choose_spec⟩).1
  have hfFun_eq : ∀ k (x : (seq k).dom), fFun x.1 = ((seq k).iso x).1 := fun k x ↦
    (hagree_le (le_max_right k _) ⟨x.1, (hexM x.1).choose_spec⟩
      (hdom_mono (le_max_right k _) (hexM x.1).choose_spec)).symm.trans
      (hagree_le (le_max_left k _) x (hdom_mono (le_max_left k _) x.2))
  have hgFun_eq : ∀ k (y : (seq k).cod), gFun y.1 = ((seq k).iso.symm y).1 := fun k y ↦ by
    let k' := (hexN y.1).choose; let K := max k k'
    let x1 := (seq k).iso.symm y; let x2 := (seq k').iso.symm ⟨y.1, (hexN y.1).choose_spec⟩
    have hx1K := hdom_mono (le_max_left k k') x1.2; have hx2K := hdom_mono (le_max_right k k') x2.2
    have h1 := (hagree_le (le_max_left k k') x1 hx1K).trans
      (congrArg Subtype.val ((seq k).iso.apply_symm_apply y))
    have h2 := (hagree_le (le_max_right k k') x2 hx2K).trans
      (congrArg Subtype.val ((seq k').iso.apply_symm_apply ⟨y.1, (hexN y.1).choose_spec⟩))
    exact congrArg Subtype.val ((seq K).iso.injective (Subtype.ext (h2.trans h1.symm)))
  have hleft : LeftInverse gFun fFun := fun x ↦ by
    obtain ⟨k, hx⟩ := hexM x; rw [hfFun_eq k ⟨x, hx⟩, hgFun_eq k ((seq k).iso ⟨x, hx⟩)]
    exact congrArg Subtype.val ((seq k).iso.symm_apply_apply ⟨x, hx⟩)
  have hright : RightInverse gFun fFun := fun y ↦ by
    obtain ⟨k, hy⟩ := hexN y; rw [hgFun_eq k ⟨y, hy⟩, hfFun_eq k ((seq k).iso.symm ⟨y, hy⟩)]
    exact congrArg Subtype.val ((seq k).iso.apply_symm_apply ⟨y, hy⟩)
  have hisom : Isometry fFun := Isometry.of_dist_eq fun x y ↦ by
    obtain ⟨k₁, hx₁⟩ := hexM x; obtain ⟨k₂, hy₂⟩ := hexM y; let K := max k₁ k₂
    rw [hfFun_eq K ⟨x, hdom_mono (le_max_left k₁ k₂) hx₁⟩,
      hfFun_eq K ⟨y, hdom_mono (le_max_right k₁ k₂) hy₂⟩]
    exact (seq K).iso.dist_eq _ _
  let e : M ≃ᵢ N := ⟨⟨fFun, gFun, hleft, hright⟩, hisom⟩
  have hmap_dist : ∀ U : Set M, (e '' U ∈ N.distinguished) ↔ U ∈ M.distinguished := fun U ↦ by
    constructor
    · intro hU; obtain ⟨m, hm⟩ := hchainN_cof (e '' U) hU; let k := 2 * m + 2
      have hsub : e '' U ⊆ (seq k).cod := hm.trans (hcoverN m)
      have hImg : ((↑) : (seq k).dom → M) '' ((seq k).iso.symm ''
          (((↑) : (seq k).cod → N) ⁻¹' (e '' U))) ∈ M.distinguished :=
        ((seq k).iso.symm.image_mem_distinguished_iff _).mpr
          (N.preimage_mem_restrict_distinguished (seq k).cod_mem hU hsub)
      have hEq : ((↑) : (seq k).dom → M) '' ((seq k).iso.symm ''
          (((↑) : (seq k).cod → N) ⁻¹' (e '' U))) = U := by
        ext x; constructor
        · rintro ⟨_, ⟨y, ⟨u, hu, hu_eq⟩, rfl⟩, rfl⟩
          rw [(hgFun_eq k y).symm, ← hu_eq]; change gFun (fFun u) ∈ U; rwa [hleft u]
        · intro hx
          refine ⟨(seq k).iso.symm ⟨e x, hsub ⟨x, hx, rfl⟩⟩, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
          rw [← hgFun_eq k ⟨e x, hsub ⟨x, hx, rfl⟩⟩]; exact hleft x
      rwa [hEq] at hImg
    · intro hU; obtain ⟨m, hm⟩ := hchainM_cof U hU; let k := 2 * m + 1
      have hsub : U ⊆ (seq k).dom := hm.trans (hcoverM m)
      have hImg : ((↑) : (seq k).cod → N) '' ((seq k).iso ''
          (((↑) : (seq k).dom → M) ⁻¹' U)) ∈ N.distinguished :=
        ((seq k).iso.image_mem_distinguished_iff _).mpr
          (M.preimage_mem_restrict_distinguished (seq k).dom_mem hU hsub)
      have hEq : ((↑) : (seq k).cod → N) '' ((seq k).iso ''
          (((↑) : (seq k).dom → M) ⁻¹' U)) = e '' U := by
        ext y; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, hx, hfFun_eq k x⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(seq k).iso ⟨x, hsub hx⟩, ⟨⟨x, hsub hx⟩, hx, rfl⟩, (hfFun_eq k ⟨x, hsub hx⟩).symm⟩
      rwa [hEq] at hImg
  exact ⟨⟨e, hmap_dist⟩, fun s ↦ hfFun_eq 0 s⟩

namespace IsMarkedFraisseLimit

/-- Any isomorphism between distinguished restrictions of two marked Fraïssé limits of `C`
extends to a global marked isomorphism between them. -/
theorem exists_iso_extending {C : Set MarkedMetricSpace.{u}} {M N : MarkedMetricSpace.{u}}
    (hM : IsMarkedFraisseLimit C M) (hN : IsMarkedFraisseLimit C N)
    (S : Set M) (T : Set N) (hS : S ∈ M.distinguished) (hT : T ∈ N.distinguished)
    (f₀ : MarkedMetricIso (M.restrict S hS) (N.restrict T hT)) :
    ∃ φ : MarkedMetricIso M N, ∀ s : S, φ s.1 = (f₀ s).1 :=
  exists_iso_extending_of_oneStep hM.age hN.age hM.cofinal hN.cofinal
    hM.exists_emb_extending hN.exists_emb_extending S T hS hT f₀

/-- **Uniqueness of marked Fraïssé limits**: any two marked Fraïssé limits of the same class `C`
are isomorphic as marked metric spaces. -/
theorem nonempty_iso {C : Set MarkedMetricSpace.{u}} {M N : MarkedMetricSpace.{u}}
    (hM : IsMarkedFraisseLimit C M) (hN : IsMarkedFraisseLimit C N) :
    Nonempty (MarkedMetricIso M N) := by
  obtain ⟨chainM, hchainM_mem, -, -, -⟩ := hM.cofinal
  obtain ⟨A, hA, ⟨α⟩⟩ := hM.age (chainM 0) (hchainM_mem 0)
  obtain ⟨e⟩ := hN.universal A hA
  let f := e.comp (α.toEmb (M.univ_mem_restrict (chainM 0) (hchainM_mem 0)))
  obtain ⟨φ, -⟩ := hM.exists_iso_extending hN (chainM 0) (Set.range f) (hchainM_mem 0)
    f.range_mem_distinguished f.toIsoRestrict
  exact ⟨φ⟩

end IsMarkedFraisseLimit

end BackAndForth

/-! ### Direct Colimits of Marked Metric Sequences -/

section DirectColimit

private def transEmb (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) :
    ∀ {m n : ℕ}, m ≤ n → MarkedMetricEmb (M m) (M n)
  | m, 0, h => by obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h; exact MarkedMetricEmb.id (hUniv 0)
  | m, n + 1, h =>
    if hle : m ≤ n then (step n).comp (transEmb M hUniv step hle)
    else by
      have hm : m = n + 1 := by omega
      subst hm; exact MarkedMetricEmb.id (hUniv (n + 1))

private lemma transEmb_refl (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) (m : ℕ) :
    transEmb M hUniv step (le_refl m) = MarkedMetricEmb.id (hUniv m) := by
  cases m with
  | zero => rfl
  | succ n =>
    change (if hle : n + 1 ≤ n then _ else _) = _; rw [dite_eq_right (Nat.not_succ_le_self n)]

private lemma transEmb_succ (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) {m n : ℕ} (h : m ≤ n) :
    transEmb M hUniv step (Nat.le_succ_of_le h) = (step n).comp (transEmb M hUniv step h) := by
  change (if hle : m ≤ n then _ else _) = _; rw [dite_eq_left h]

private lemma transEmb_trans (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) :
    (transEmb M hUniv step h₂).comp (transEmb M hUniv step h₁) =
      transEmb M hUniv step (h₁.trans h₂) := by
  induction k with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h₂
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h₁; simp [transEmb_refl]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h₂ with rfl | hlt
    · simp [transEmb_refl]
    · have h₂' := Nat.le_of_lt_succ hlt
      rw [transEmb_succ M hUniv step h₂', transEmb_succ M hUniv step (h₁.trans h₂'),
        MarkedMetricEmb.comp_assoc, ih h₂']

private lemma transEmb_trans_apply (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k)
    (x : M m) :
    transEmb M hUniv step h₂ (transEmb M hUniv step h₁ x) =
      transEmb M hUniv step (h₁.trans h₂) x :=
  DFunLike.congr_fun (transEmb_trans M hUniv step h₁ h₂) x

private lemma transEmb_dist_eq (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) {m n k : ℕ} (hm : m ≤ k) (hn : n ≤ k)
    (x : M m) (y : M n) :
    dist (transEmb M hUniv step hm x) (transEmb M hUniv step hn y) =
      dist (transEmb M hUniv step (le_max_left m n) x)
        (transEmb M hUniv step (le_max_right m n) y) := by
  rw [← (transEmb M hUniv step (max_le hm hn)).dist_eq, transEmb_trans_apply, transEmb_trans_apply]

private def dirSetoid (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) : Setoid (Σ n : ℕ, M n) where
  r p q :=
    transEmb M hUniv step (le_max_left p.1 q.1) p.2 =
      transEmb M hUniv step (le_max_right p.1 q.1) q.2
  iseqv :=
    ⟨fun _ ↦ rfl,
     fun {p q} hpq ↦ by
       have h := congrArg (transEmb M hUniv step (show max p.1 q.1 ≤ max q.1 p.1 by omega)) hpq
       simpa only [transEmb_trans_apply] using h.symm,
     fun {p q r} hpq hqr ↦ by
       let K := max (max p.1 q.1) r.1
       have h1 := congrArg (transEmb M hUniv step (show max p.1 q.1 ≤ K by omega)) hpq
       have h2 := congrArg (transEmb M hUniv step (show max q.1 r.1 ≤ K by omega)) hqr
       simp only [transEmb_trans_apply] at h1 h2
       refine (transEmb M hUniv step (show max p.1 r.1 ≤ K by omega)).injective ?_
       simp only [transEmb_trans_apply]; exact h1.trans h2⟩

private lemma dirSetoid_iff_at (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) {p q : Σ n : ℕ, M n} {k : ℕ}
    (hp : p.1 ≤ k) (hq : q.1 ≤ k) :
    (dirSetoid M hUniv step).r p q ↔
      transEmb M hUniv step hp p.2 = transEmb M hUniv step hq q.2 := by
  constructor
  · intro h
    simpa only [transEmb_trans_apply] using congrArg (transEmb M hUniv step (max_le hp hq)) h
  · intro h; refine (transEmb M hUniv step (max_le hp hq)).injective ?_
    simpa only [transEmb_trans_apply] using h

private def dirDist (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1)))
    (a b : Quotient (dirSetoid M hUniv step)) : ℝ :=
  Quotient.liftOn₂ a b
    (fun p q ↦ dist (transEmb M hUniv step (le_max_left p.1 q.1) p.2)
      (transEmb M hUniv step (le_max_right p.1 q.1) q.2))
    (fun p₁ q₁ p₂ q₂ hp hq ↦ by
      let K := max (max p₁.1 q₁.1) (max p₂.1 q₂.1)
      have hp' := (dirSetoid_iff_at M hUniv step (show p₁.1 ≤ K by omega)
        (show p₂.1 ≤ K by omega)).mp hp
      have hq' := (dirSetoid_iff_at M hUniv step (show q₁.1 ≤ K by omega)
        (show q₂.1 ≤ K by omega)).mp hq
      rw [← transEmb_dist_eq M hUniv step (show p₁.1 ≤ K by omega) (show q₁.1 ≤ K by omega),
        ← transEmb_dist_eq M hUniv step (show p₂.1 ≤ K by omega) (show q₂.1 ≤ K by omega),
        hp', hq'])

@[instance_reducible]
private def dirMetricSpace (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) :
    MetricSpace (Quotient (dirSetoid M hUniv step)) where
  dist := dirDist M hUniv step
  dist_self x := Quotient.inductionOn x fun _ ↦ dist_self _
  dist_comm x y := Quotient.inductionOn₂ x y fun p q ↦ by
    change dist _ _ = dist _ _; let K := max p.1 q.1
    rw [← transEmb_dist_eq M hUniv step (show p.1 ≤ K by omega) (show q.1 ≤ K by omega),
      ← transEmb_dist_eq M hUniv step (show q.1 ≤ K by omega) (show p.1 ≤ K by omega), dist_comm]
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun p q r ↦ by
    change dist _ _ ≤ dist _ _ + dist _ _; let K := max (max p.1 q.1) r.1
    rw [← transEmb_dist_eq M hUniv step (show p.1 ≤ K by omega) (show r.1 ≤ K by omega),
      ← transEmb_dist_eq M hUniv step (show p.1 ≤ K by omega) (show q.1 ≤ K by omega),
      ← transEmb_dist_eq M hUniv step (show q.1 ≤ K by omega) (show r.1 ≤ K by omega)]
    exact dist_triangle _ _ _
  eq_of_dist_eq_zero {x y} h := Quotient.inductionOn₂ x y
    (fun _ _ h' ↦ Quotient.sound (eq_of_dist_eq_zero h')) h

private def dirInclFun (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) (n : ℕ) (x : M n) :
    Quotient (dirSetoid M hUniv step) :=
  Quotient.mk (dirSetoid M hUniv step) ⟨n, x⟩

private lemma dirInclFun_comp (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) {m n : ℕ} (h : m ≤ n) (x : M m) :
    dirInclFun M hUniv step n (transEmb M hUniv step h x) = dirInclFun M hUniv step m x := by
  refine Quotient.sound ((dirSetoid_iff_at M hUniv step (le_refl n) h).mpr ?_)
  rw [transEmb_refl, MarkedMetricEmb.id_apply]

private lemma dirInclFun_injective (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) (n : ℕ) :
    Injective (dirInclFun M hUniv step n) := fun _ _ hxy ↦ by
  have h := (dirSetoid_iff_at M hUniv step (le_refl n) (le_refl n)).mp (Quotient.exact hxy)
  simpa only [transEmb_refl, MarkedMetricEmb.id_apply] using h

private lemma dirInclFun_image_lift (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) {n k : ℕ} (h : n ≤ k) (T : Set (M n)) :
    dirInclFun M hUniv step n '' T =
      dirInclFun M hUniv step k '' (transEmb M hUniv step h '' T) := by
  rw [Set.image_image]
  exact Set.image_congr fun x _ ↦ (dirInclFun_comp M hUniv step h x).symm

private def dirLimit (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) : MarkedMetricSpace.{u} where
  carrier := Quotient (dirSetoid M hUniv step)
  metricSpace := dirMetricSpace M hUniv step
  distinguished := {S | ∃ n : ℕ, ∃ T ∈ (M n).distinguished, S = dirInclFun M hUniv step n '' T}
  countable_distinguished := by
    let idx := Σ n : ℕ, {T : Set (M n) // T ∈ (M n).distinguished}
    have _ : ∀ n, Countable {T : Set (M n) // T ∈ (M n).distinguished} := fun n ↦
      Set.countable_coe_iff.mpr (M n).countable_distinguished
    have _ : Countable idx := inferInstance
    refine (Set.countable_range (fun p : idx ↦ dirInclFun M hUniv step p.1 '' p.2.1)).mono ?_
    rintro S ⟨n, T, hT, hS⟩; exact ⟨⟨n, ⟨T, hT⟩⟩, hS.symm⟩
  inter_mem := by
    rintro A B ⟨n₁, T₁, hT₁, rfl⟩ ⟨n₂, T₂, hT₂, rfl⟩ hne; let k := max n₁ n₂
    let T₁' := transEmb M hUniv step (le_max_left n₁ n₂) '' T₁
    let T₂' := transEmb M hUniv step (le_max_right n₁ n₂) '' T₂
    have hT₁' :=
      ((transEmb M hUniv step (le_max_left n₁ n₂)).image_mem_distinguished_iff T₁).mpr hT₁
    have hT₂' :=
      ((transEmb M hUniv step (le_max_right n₁ n₂)).image_mem_distinguished_iff T₂).mpr hT₂
    rw [dirInclFun_image_lift M hUniv step (le_max_left n₁ n₂) T₁,
      dirInclFun_image_lift M hUniv step (le_max_right n₁ n₂) T₂,
      ← Set.image_inter (dirInclFun_injective M hUniv step k)] at hne ⊢
    obtain ⟨_, x, hx, rfl⟩ := hne
    exact ⟨k, T₁' ∩ T₂', (M k).inter_mem hT₁' hT₂' ⟨x, hx⟩, rfl⟩

private def dirInclEmb (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) (n : ℕ) :
    MarkedMetricEmb (M n) (dirLimit M hUniv step) where
  toFun := dirInclFun M hUniv step n
  isometry' := Isometry.of_dist_eq fun x y ↦
    (transEmb M hUniv step (le_max_left n n)).dist_eq x y
  range_mem := ⟨n, Set.univ, hUniv n, by
    change Set.range (dirInclFun M hUniv step n) = dirInclFun M hUniv step n '' Set.univ
    rw [Set.image_univ]⟩
  image_mem_iff S := by
    change (∃ m : ℕ, ∃ T ∈ (M m).distinguished,
        dirInclFun M hUniv step n '' S = dirInclFun M hUniv step m '' T) ↔
      S ∈ (M n).distinguished
    constructor
    · rintro ⟨m, T, hT, hEq⟩; let k := max n m
      rw [dirInclFun_image_lift M hUniv step (le_max_left n m) S,
        dirInclFun_image_lift M hUniv step (le_max_right n m) T] at hEq
      have hSub := Set.image_injective.mpr (dirInclFun_injective M hUniv step k) hEq
      have hT' := ((transEmb M hUniv step (le_max_right n m)).image_mem_distinguished_iff T).mpr hT
      rw [← hSub] at hT'
      exact ((transEmb M hUniv step (le_max_left n m)).image_mem_distinguished_iff S).mp hT'
    · intro hS; exact ⟨n, S, hS, rfl⟩

private lemma dirLimit_cofinal (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) :
    ∃ chain : ℕ → Set (dirLimit M hUniv step),
      (∀ n, chain n ∈ (dirLimit M hUniv step).distinguished) ∧ Monotone chain ∧
      (⋃ n, chain n) = Set.univ ∧
      ∀ S ∈ (dirLimit M hUniv step).distinguished, ∃ n, S ⊆ chain n := by
  refine ⟨fun n ↦ Set.range (dirInclEmb M hUniv step n),
    fun n ↦ (dirInclEmb M hUniv step n).range_mem_distinguished,
    fun _ _ hmn _ ⟨x, hx⟩ ↦ ⟨transEmb M hUniv step hmn x, hx ▸ dirInclFun_comp M hUniv step hmn x⟩,
    Set.eq_univ_iff_forall.mpr fun y ↦ Quotient.inductionOn y fun ⟨n, x⟩ ↦
      Set.mem_iUnion.mpr ⟨n, ⟨x, rfl⟩⟩,
    fun _ ⟨n, _, _, hEq⟩ ↦ ⟨n, hEq ▸ Set.image_subset_range _ _⟩⟩

private lemma dirLimit_age (M : ℕ → MarkedMetricSpace.{u})
    (hUniv : ∀ n, Set.univ ∈ (M n).distinguished)
    (step : ∀ n, MarkedMetricEmb (M n) (M (n + 1))) {C : Set MarkedMetricSpace.{u}}
    (hM : ∀ n, M n ∈ C) (hHP : MarkedMetricClass.HasHP C) :
    ∀ S (hS : S ∈ (dirLimit M hUniv step).distinguished),
      ∃ A ∈ C, Nonempty (MarkedMetricIso ((dirLimit M hUniv step).restrict S hS) A) := by
  intro S hS; rcases hS with ⟨n, T, hT, hEq⟩
  let f := (dirInclEmb M hUniv step n).comp ((M n).restrictEmb T hT)
  have hRange : Set.range f = S := by
    rw [hEq]; ext z; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨A, hA, ⟨α⟩⟩ := hHP (M n) (hM n) T hT
  have hIsoRange : ∀ {S' : Set (dirLimit M hUniv step)} (hEq' : Set.range f = S')
      (hS' : S' ∈ (dirLimit M hUniv step).distinguished),
      MarkedMetricIso ((dirLimit M hUniv step).restrict S' hS')
        ((dirLimit M hUniv step).restrict (Set.range f) f.range_mem_distinguished) := by
    rintro S' rfl _; exact MarkedMetricIso.refl _
  exact ⟨A, hA, ⟨((hIsoRange hRange _).trans f.toIsoRestrict.symm).trans α⟩⟩

end DirectColimit

/-! ### Existence of Marked Fraïssé Limits -/

section Existence

/-- Marked isomorphism between restrictions to equal distinguished subsets `S₁ = S₂`. -/
def restrictCongr (M : MarkedMetricSpace.{u}) {S₁ S₂ : Set M}
    (hS₁ : S₁ ∈ M.distinguished) (hS₂ : S₂ ∈ M.distinguished) (hEq : S₁ = S₂) :
    MarkedMetricIso (M.restrict S₁ hS₁) (M.restrict S₂ hS₂) where
  toIsometryEquiv :=
    { toFun x := ⟨x.1, hEq ▸ x.2⟩
      invFun y := ⟨y.1, hEq.symm ▸ y.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  map_distinguished_iff U := by
    subst hEq; change ((↑) : S₁ → M) '' ((fun x : S₁ ↦ (⟨x.1, x.2⟩ : S₁)) '' U) ∈
      M.distinguished ↔ ((↑) : S₁ → M) '' U ∈ M.distinguished
    have hU : (fun x : S₁ ↦ (⟨x.1, x.2⟩ : S₁)) '' U = U := by
      ext z; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hz ↦ ⟨z, hz, rfl⟩⟩
    rw [hU]

private def embDomCongr {A A' B : MarkedMetricSpace.{u}} (hEq : A = A')
    (e : MarkedMetricEmb A B) : MarkedMetricEmb A' B where
  toFun x := e (cast (congrArg MarkedMetricSpace.carrier hEq.symm) x)
  isometry' := Isometry.of_dist_eq fun x y ↦ by subst hEq; exact e.dist_eq x y
  range_mem := by subst hEq; exact e.range_mem_distinguished
  image_mem_iff S := by subst hEq; exact e.image_mem_distinguished_iff S

private structure FraissePrefix (C : Set MarkedMetricSpace.{u}) (k : ℕ) where
  last : MarkedMetricSpace.{u}
  last_mem : last ∈ C
  obj : ℕ → MarkedMetricSpace.{u}
  obj_mem : ∀ n, n ≤ k → obj n ∈ C
  embToLast : ∀ n, n ≤ k → MarkedMetricEmb (obj n) last

private def FraissePrefix.extend {C : Set MarkedMetricSpace.{u}}
    (hUnivC : ∀ M ∈ C, Set.univ ∈ M.distinguished) {k : ℕ}
    (P : FraissePrefix C k) (D : MarkedMetricSpace.{u}) (hD : D ∈ C)
    (e : MarkedMetricEmb P.last D) : FraissePrefix C (k + 1) where
  last := D; last_mem := hD; obj n := if n ≤ k then P.obj n else D
  obj_mem n _ := by
    by_cases h : n ≤ k
    · simp only [ite_eq_left h]; exact P.obj_mem n h
    · simp only [ite_eq_right h]; exact hD
  embToLast n _ :=
    if h : n ≤ k then embDomCongr (ite_eq_left h).symm (e.comp (P.embToLast n h))
    else embDomCongr (ite_eq_right h).symm (MarkedMetricEmb.id (hUnivC D hD))

private lemma FraissePrefix.extend_embToLast_le {C : Set MarkedMetricSpace.{u}}
    (hUnivC : ∀ M ∈ C, Set.univ ∈ M.distinguished) {k : ℕ}
    (P : FraissePrefix C k) (D : MarkedMetricSpace.{u}) (hD : D ∈ C)
    (e : MarkedMetricEmb P.last D) {n : ℕ} (hn : n ≤ k + 1) (h : n ≤ k)
    (x : (P.extend hUnivC D hD e).obj n) :
    (P.extend hUnivC D hD e).embToLast n hn x =
      e (P.embToLast n h (cast (congrArg MarkedMetricSpace.carrier (ite_eq_left h)) x)) := by
  change (if h' : n ≤ k then
      embDomCongr (ite_eq_left h').symm (e.comp (P.embToLast n h'))
    else embDomCongr (ite_eq_right h').symm (MarkedMetricEmb.id (hUnivC D hD))) x = _
  rw [dite_eq_left h]; rfl

private lemma FraissePrefix.extend_embToLast_gt {C : Set MarkedMetricSpace.{u}}
    (hUnivC : ∀ M ∈ C, Set.univ ∈ M.distinguished) {k : ℕ}
    (P : FraissePrefix C k) (D : MarkedMetricSpace.{u}) (hD : D ∈ C)
    (e : MarkedMetricEmb P.last D) (hn : k + 1 ≤ k + 1) (h : ¬ k + 1 ≤ k)
    (x : (P.extend hUnivC D hD e).obj (k + 1)) :
    (P.extend hUnivC D hD e).embToLast (k + 1) hn x =
      cast (congrArg MarkedMetricSpace.carrier (ite_eq_right h)) x := by
  change (if h' : k + 1 ≤ k then
      embDomCongr (ite_eq_left h').symm (e.comp (P.embToLast (k + 1) h'))
    else embDomCongr (ite_eq_right h').symm (MarkedMetricEmb.id (hUnivC D hD))) x = _
  rw [dite_eq_right h]; rfl

/-- **Existence of marked Fraïssé limits**: every marked Fraïssé class `C` admits a marked
Fraïssé limit `M` in the same universe. -/
theorem IsMarkedFraisse.exists_limit {C : Set MarkedMetricSpace.{u}} (hC : IsMarkedFraisse C) :
    ∃ M : MarkedMetricSpace.{u}, IsMarkedFraisseLimit C M := by
  classical
  obtain ⟨C₀, hC₀_sub, hC₀_cnt, hC₀_skel⟩ := hC.essentiallyCountable
  obtain ⟨M₀, hM₀⟩ := hC.nonempty; obtain ⟨N₀, hN₀, -⟩ := hC₀_skel M₀ hM₀
  obtain ⟨enumC₀, henumC₀_surj⟩ := hC₀_cnt.exists_surjective ⟨N₀, hN₀⟩
  let enumC : ℕ → MarkedMetricSpace.{u} := fun k ↦ (enumC₀ k).1
  have henumC_mem : ∀ k, enumC k ∈ C := fun k ↦ hC₀_sub (enumC₀ k).2
  have henumC_iso : ∀ B ∈ C, ∃ k, Nonempty (MarkedMetricIso B (enumC k)) := fun B hB ↦ by
    obtain ⟨B', hB', hIso⟩ := hC₀_skel B hB; obtain ⟨k, hk⟩ := henumC₀_surj ⟨B', hB'⟩
    exact ⟨k, by simpa [enumC, hk] using hIso⟩
  let enumDist (A : MarkedMetricSpace.{u}) (hA : A ∈ C) :
      ℕ → {S : Set A // S ∈ A.distinguished} :=
    (A.countable_distinguished.exists_surjective ⟨Set.univ, hC.univ_mem A hA⟩).choose
  have henumDist_surj (A : MarkedMetricSpace.{u}) (hA : A ∈ C) :
      Surjective (enumDist A hA) :=
    (A.countable_distinguished.exists_surjective ⟨Set.univ, hC.univ_mem A hA⟩).choose_spec
  let hpTarget (A : MarkedMetricSpace.{u}) (hA : A ∈ C) (S : Set A) (hS : S ∈ A.distinguished) :
      MarkedMetricSpace.{u} := (hC.hp A hA S hS).choose
  have hhpTarget_mem (A : MarkedMetricSpace.{u}) (hA : A ∈ C) (S : Set A)
      (hS : S ∈ A.distinguished) : hpTarget A hA S hS ∈ C := (hC.hp A hA S hS).choose_spec.1
  let hpIso (A : MarkedMetricSpace.{u}) (hA : A ∈ C) (S : Set A) (hS : S ∈ A.distinguished) :
      MarkedMetricIso (A.restrict S hS) (hpTarget A hA S hS) :=
    Classical.choice (hC.hp A hA S hS).choose_spec.2
  let enumQuot (A B : MarkedMetricSpace.{u}) (hA : A ∈ C) (hB : B ∈ C)
      (hne : Nonempty (Quotient (MarkedMetricEmb.autSetoid A B))) :
      ℕ → Quotient (MarkedMetricEmb.autSetoid A B) :=
    (@countable_iff_exists_surjective _ hne).mp (hC.countable_emb_quot A hA B hB) |>.choose
  have henumQuot_surj (A B : MarkedMetricSpace.{u}) (hA : A ∈ C) (hB : B ∈ C)
      (hne : Nonempty (Quotient (MarkedMetricEmb.autSetoid A B))) :
      Surjective (enumQuot A B hA hB hne) :=
    (@countable_iff_exists_surjective _ hne).mp (hC.countable_emb_quot A hA B hB) |>.choose_spec
  let oddStep (k : ℕ) (P : FraissePrefix C k) (n sIdx bIdx eIdx : ℕ) :
      Σ' (D : MarkedMetricSpace.{u}) (_ : D ∈ C), MarkedMetricEmb P.last D :=
    if hnk : n ≤ k then
      let X := P.obj n; let hX := P.obj_mem n hnk; let Ssub := enumDist X hX sIdx
      let A := hpTarget X hX Ssub.1 Ssub.2; let hA := hhpTarget_mem X hX Ssub.1 Ssub.2
      let α := hpIso X hX Ssub.1 Ssub.2; let B := enumC bIdx; let hB := henumC_mem bIdx
      if hne : Nonempty (Quotient (MarkedMetricEmb.autSetoid A B)) then
        let i₁ := (P.embToLast n hnk).comp
          ((X.restrictEmb Ssub.1 Ssub.2).comp (α.symm.toEmb (hC.univ_mem A hA)))
        let hAP := hC.ap A hA P.last P.last_mem B hB i₁
          (Quotient.out (enumQuot A B hA hB hne eIdx))
        ⟨hAP.choose, hAP.choose_spec.1, hAP.choose_spec.2.choose⟩
      else ⟨P.last, P.last_mem, MarkedMetricEmb.id (hC.univ_mem P.last P.last_mem)⟩
    else ⟨P.last, P.last_mem, MarkedMetricEmb.id (hC.univ_mem P.last P.last_mem)⟩
  let nextStep (k : ℕ) (P : FraissePrefix C k) :
      Σ' (D : MarkedMetricSpace.{u}) (_ : D ∈ C), MarkedMetricEmb P.last D :=
    if k % 2 = 0 then
      let hJEP := hC.jep P.last P.last_mem (enumC (k / 2)) (henumC_mem (k / 2))
      ⟨hJEP.choose, hJEP.choose_spec.1, Classical.choice hJEP.choose_spec.2.1⟩
    else
      let p1 := Nat.unpair (k / 2); let p2 := Nat.unpair p1.2; let p3 := Nat.unpair p2.2
      oddStep k P p1.1 p2.1 p3.1 p3.2
  let basePrefix : FraissePrefix C 0 :=
    ⟨enumC 0, henumC_mem 0, fun _ ↦ enumC 0, fun _ _ ↦ henumC_mem 0,
      fun _ _ ↦ MarkedMetricEmb.id (hC.univ_mem (enumC 0) (henumC_mem 0))⟩
  let pref : ∀ k : ℕ, FraissePrefix C k :=
    Nat.rec basePrefix fun k P ↦
      P.extend hC.univ_mem (nextStep k P).1 (nextStep k P).2.1 (nextStep k P).2.2
  let M : ℕ → MarkedMetricSpace.{u} := fun k ↦ (pref k).last
  have hM : ∀ k, M k ∈ C := fun k ↦ (pref k).last_mem
  have hUniv : ∀ k, Set.univ ∈ (M k).distinguished := fun k ↦ hC.univ_mem (M k) (hM k)
  let step : ∀ k, MarkedMetricEmb (M k) (M (k + 1)) := fun k ↦ (nextStep k (pref k)).2.2
  have hobj_eq : ∀ {n k : ℕ}, n ≤ k → (pref k).obj n = M n := by
    intro n k; induction k with
    | zero => intro hn; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn; rfl
    | succ k ih =>
      intro hn; change (if n ≤ k then (pref k).obj n else (nextStep k (pref k)).1) = M n
      by_cases h : n ≤ k
      · rw [ite_eq_left h]; exact ih h
      · have hnk : n = k + 1 := by omega
        subst hnk; rw [ite_eq_right h]; rfl
  have hembToLast_eq : ∀ {n k : ℕ} (hn : n ≤ k) (x : (pref k).obj n),
      (pref k).embToLast n hn x =
        transEmb M hUniv step hn (cast (congrArg MarkedMetricSpace.carrier (hobj_eq hn)) x) := by
    intro n k; induction k with
    | zero =>
      intro hn x; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
      simp [transEmb_refl, pref, basePrefix]
    | succ k ih =>
      intro hn x; by_cases h : n ≤ k
      · have hGoal := FraissePrefix.extend_embToLast_le hC.univ_mem (pref k) (nextStep k (pref k)).1
          (nextStep k (pref k)).2.1 (nextStep k (pref k)).2.2 hn h x
        change (pref (k + 1)).embToLast n hn x = _ at hGoal
        rw [hGoal, ih h, transEmb_succ M hUniv step h, MarkedMetricEmb.comp_apply]
        congr 1; exact congrArg (transEmb M hUniv step h) (cast_cast _ _ x)
      · obtain rfl : n = k + 1 := by omega
        have hGoal := FraissePrefix.extend_embToLast_gt hC.univ_mem (pref k) (nextStep k (pref k)).1
          (nextStep k (pref k)).2.1 (nextStep k (pref k)).2.2 hn h x
        change (pref (k + 1)).embToLast (k + 1) hn x = _ at hGoal
        rw [hGoal, transEmb_refl, MarkedMetricEmb.id_apply]; rfl
  let L := dirLimit M hUniv step
  have hAgeL := dirLimit_age M hUniv step hM hC.hp; have hCofL := dirLimit_cofinal M hUniv step
  have hUnivL : ∀ B ∈ C, Nonempty (MarkedMetricEmb B L) := fun B hB ↦ by
    obtain ⟨m, ⟨β⟩⟩ := henumC_iso B hB; let k := 2 * m
    have hD : M (k + 1) = (hC.jep (pref k).last (pref k).last_mem
        (enumC m) (henumC_mem m)).choose := by
      change (nextStep k (pref k)).1 = _
      simp only [nextStep, ite_eq_left (by omega : k % 2 = 0), show k / 2 = m by omega]
    let eJEP := Classical.choice (hC.jep (pref k).last (pref k).last_mem
      (enumC m) (henumC_mem m)).choose_spec.2.2
    exact ⟨(dirInclEmb M hUniv step (k + 1)).comp
      ((hD.symm ▸ eJEP).comp (β.toEmb (hC.univ_mem B hB)))⟩
  have hExtL : ∀ (S : Set L) (hS : S ∈ L.distinguished) (B₀ : MarkedMetricSpace.{u})
      (_hB₀ : B₀ ∈ C) (j : MarkedMetricEmb (L.restrict S hS) B₀),
      ∃ emb : MarkedMetricEmb B₀ L, ∀ s : S, emb (j s) = s.1 := by
    intro S hS B₀ hB₀ j
    have hS' : S ∈ L.distinguished := hS; obtain ⟨n, T, hT, hSEq⟩ := hS'
    obtain ⟨sIdx, hsIdx⟩ := henumDist_surj (M n) (hM n) ⟨T, hT⟩
    obtain ⟨bIdx, ⟨β⟩⟩ := henumC_iso B₀ hB₀
    let A := hpTarget (M n) (hM n) T hT; have hA := hhpTarget_mem (M n) (hM n) T hT
    let α := hpIso (M n) (hM n) T hT; let B := enumC bIdx; have hB := henumC_mem bIdx
    let fT := (dirInclEmb M hUniv step n).comp ((M n).restrictEmb T hT)
    have hRange : Set.range fT = S := by
      rw [hSEq]; ext z; constructor
      · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    let γ := fT.toIsoRestrict.trans (restrictCongr L fT.range_mem_distinguished hS hRange)
    let j' := (β.toEmb (hC.univ_mem B₀ hB₀)).comp
      (j.comp ((γ.toEmb ((M n).univ_mem_restrict T hT)).comp (α.symm.toEmb (hC.univ_mem A hA))))
    have hne : Nonempty (Quotient (MarkedMetricEmb.autSetoid A B)) := ⟨Quotient.mk _ j'⟩
    obtain ⟨eIdx, heIdx⟩ := henumQuot_surj A B hA hB hne (Quotient.mk _ j')
    let i₂ := Quotient.out (enumQuot A B hA hB hne eIdx)
    obtain ⟨ψ, hψ⟩ := MarkedMetricEmb.autSetoid_iff_apply.mp (Quotient.exact
      (show Quotient.mk (MarkedMetricEmb.autSetoid A B) j' = Quotient.mk _ i₂ by
        rw [← heIdx, Quotient.out_eq]))
    let m := Nat.pair n (Nat.pair sIdx (Nat.pair bIdx eIdx)); let k := 2 * m + 1
    have hdiv : k / 2 = m := by omega
    have hnk : n ≤ k := Nat.le_trans (by simpa [m] using Nat.unpair_left_le m) (by omega)
    have hX_eq : (pref k).obj n = M n := hobj_eq hnk
    have hnext_odd : nextStep k (pref k) = oddStep k (pref k) n sIdx bIdx eIdx := by
      change (if k % 2 = 0 then _ else _) = _; rw [ite_eq_right (by omega : k % 2 ≠ 0)]
      dsimp only; simp only [hdiv, m, Nat.unpair_pair]
    have hAP_step : ∃ k₂ : MarkedMetricEmb B (M (k + 1)), ∀ a : A, k₂ (i₂ a) =
        step k (transEmb M hUniv step hnk ((M n).restrictEmb T hT (α.symm a))) := by
      have hgen : ∀ (X : MarkedMetricSpace.{u}) (hX : X ∈ C)
          (eToLast : MarkedMetricEmb X (pref k).last) (hEqX : X = M n),
          (∀ x : X, eToLast x =
            transEmb M hUniv step hnk (cast (congrArg MarkedMetricSpace.carrier hEqX) x)) →
          ∀ (Ssub : {S : Set X // S ∈ X.distinguished})
          (hSsub : Ssub = cast (congrArg (fun Y : MarkedMetricSpace.{u} ↦
            {S : Set Y // S ∈ Y.distinguished}) hEqX.symm) ⟨T, hT⟩)
          (D : MarkedMetricSpace.{u}) (hD : D ∈ C) (stepK : MarkedMetricEmb (pref k).last D),
          (⟨D, hD, stepK⟩ : Σ' (D' : MarkedMetricSpace.{u}) (_ : D' ∈ C),
            MarkedMetricEmb (pref k).last D') =
            (let A' := hpTarget X hX Ssub.1 Ssub.2; let hA' := hhpTarget_mem X hX Ssub.1 Ssub.2
             let α' := hpIso X hX Ssub.1 Ssub.2
             if hne' : Nonempty (Quotient (MarkedMetricEmb.autSetoid A' B)) then
               let i₁' := eToLast.comp
                 ((X.restrictEmb Ssub.1 Ssub.2).comp (α'.symm.toEmb (hC.univ_mem A' hA')))
               let hAP := hC.ap A' hA' (pref k).last (pref k).last_mem B hB i₁'
                 (Quotient.out (enumQuot A' B hA' hB hne' eIdx))
               ⟨hAP.choose, hAP.choose_spec.1, hAP.choose_spec.2.choose⟩
             else ⟨(pref k).last, (pref k).last_mem,
               MarkedMetricEmb.id (hC.univ_mem (pref k).last (pref k).last_mem)⟩) →
          ∃ k₂ : MarkedMetricEmb B D, ∀ a : A, k₂ (i₂ a) =
            stepK (transEmb M hUniv step hnk ((M n).restrictEmb T hT (α.symm a))) := by
        intro X hX eToLast hEqX heToLast Ssub hSsub D hD stepK hDS
        subst hEqX; subst hSsub; dsimp only at hDS; rw [dite_eq_left hne] at hDS
        let i₁ := eToLast.comp (((M n).restrictEmb T hT).comp (α.symm.toEmb (hC.univ_mem A hA)))
        let hAP := hC.ap A hA (pref k).last (pref k).last_mem B hB i₁ i₂
        have hD_eq : D = hAP.choose := congrArg PSigma.fst hDS
        refine ⟨hD_eq.symm ▸ hAP.choose_spec.2.choose_spec.choose, fun a ↦ ?_⟩
        have hstep_eq : stepK = hD_eq.symm ▸ hAP.choose_spec.2.choose := by cases hDS; rfl
        have hcomm_a := DFunLike.congr_fun hAP.choose_spec.2.choose_spec.choose_spec a
        have heval : (hD_eq.symm ▸ hAP.choose_spec.2.choose_spec.choose : MarkedMetricEmb B D)
            (i₂ a) = stepK (i₁ a) := by rw [hstep_eq]; cases hD_eq; exact hcomm_a.symm
        rw [heval]; congr 1; exact heToLast (((M n).restrictEmb T hT) (α.symm a))
      have hSsub_cast : enumDist ((pref k).obj n) ((pref k).obj_mem n hnk) sIdx =
          cast (congrArg (fun Y : MarkedMetricSpace.{u} ↦
            {S : Set Y // S ∈ Y.distinguished}) hX_eq.symm) ⟨T, hT⟩ := by
        have hgenS : ∀ {Y : MarkedMetricSpace.{u}} (hY : Y ∈ C) (hEq : Y = M n),
            enumDist Y hY sIdx = cast (congrArg (fun Z : MarkedMetricSpace.{u} ↦
              {S : Set Z // S ∈ Z.distinguished}) hEq.symm) ⟨T, hT⟩ := by
          rintro Y hY rfl; exact hsIdx
        exact hgenS ((pref k).obj_mem n hnk) hX_eq
      refine hgen ((pref k).obj n) ((pref k).obj_mem n hnk) ((pref k).embToLast n hnk)
        hX_eq (hembToLast_eq hnk) (enumDist ((pref k).obj n) ((pref k).obj_mem n hnk) sIdx)
        hSsub_cast (M (k + 1)) (hM (k + 1)) (step k) ?_
      change nextStep k (pref k) = _; rw [hnext_odd]; dsimp only [oddStep]; rw [dite_eq_left hnk]
    obtain ⟨k₂, hk₂⟩ := hAP_step
    refine ⟨(dirInclEmb M hUniv step (k + 1)).comp
      (k₂.comp ((ψ.toEmb (hC.univ_mem B hB)).comp (β.toEmb (hC.univ_mem B₀ hB₀)))), fun s ↦ ?_⟩
    let t := γ.symm s; let a := α t
    have hψ_eq : ψ (β (j s)) = i₂ a := by
      have hj'a : j' a = β (j s) := by
        change β (j (γ (α.symm a))) = β (j s)
        rw [α.symm_apply_apply t, γ.apply_symm_apply s]
      rw [← hj'a]; exact hψ a
    calc dirInclEmb M hUniv step (k + 1) (k₂ (ψ (β (j s))))
        = dirInclEmb M hUniv step (k + 1) (k₂ (i₂ a)) := by rw [hψ_eq]
      _ = dirInclEmb M hUniv step (k + 1)
            (step k (transEmb M hUniv step hnk ((M n).restrictEmb T hT (α.symm a)))) := by
          rw [hk₂ a]
      _ = dirInclEmb M hUniv step (k + 1)
            (transEmb M hUniv step (Nat.le_succ_of_le hnk) t.1) := by
          rw [α.symm_apply_apply, MarkedMetricSpace.restrictEmb_apply,
            transEmb_succ M hUniv step hnk]; rfl
      _ = dirInclEmb M hUniv step n t.1 := dirInclFun_comp M hUniv step (Nat.le_succ_of_le hnk) t.1
      _ = s.1 := congrArg Subtype.val (γ.apply_symm_apply s)
  exact ⟨L, ⟨hAgeL, hCofL, hUnivL,
    exists_iso_extending_of_oneStep hAgeL hAgeL hCofL hCofL hExtL hExtL⟩⟩

end Existence

end Papers.arxiv_2502_14813
