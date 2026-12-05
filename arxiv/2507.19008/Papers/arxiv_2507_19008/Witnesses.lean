module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Jurgensen, "A Proof of the
   Schröder-Bernstein Theorem in ACL2", arXiv:2507.19008, https://arxiv.org/abs/2507.19008,
   DOI: https://doi.org/10.4204/EPTCS.423.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2507_19008.Chains
public import Papers.arxiv_2507_19008.Informal

import Mathlib.Data.Fin.Basic

/-!
# Formal ACL2 Bijective Witness and Verification

Formalization of Section 3.4 ("The Bijective Witness") of Grant Jurgensen, *"A Proof of the
Schröder–Bernstein Theorem in ACL2"* (`arXiv:2507.19008`). Defines the piecewise bijective witness
`sbWitness` (`sb-witness`), proves the inverse-existence lemmas `inGImagep_of_inQStopper`
(`in-g-imagep-when-in-q-stopper`) and `inFImagep_of_not_inQStopper`
(`in-f-imagep-when-not-in-q-stopper`), shows chain preservation `chainEq_sbWitness`
(`chain=-of-sb-witness`), establishes codomain containment, injectivity, and surjectivity of
`sbWitness`, and proves non-degenerate intended-domain sanity checks covering cyclic chains,
non-stoppers, $P$-stoppers, and $Q$-stoppers (both for disjoint and overlapping sets).

## Main declarations

- `Papers.arxiv_2507_19008.sbWitness`: the non-computable piecewise witness `sb-witness`.
- `Papers.arxiv_2507_19008.inGImagep_of_inQStopper`,
  `Papers.arxiv_2507_19008.inFImagep_of_not_inQStopper`: image membership lemmas ensuring that
  `gInverse` and `fInverse` are well-defined in their respective cases.
- `Papers.arxiv_2507_19008.chainEq_sbWitness`: chain preservation for `sbWitness`.
- `Papers.arxiv_2507_19008.mem_cod_sbWitness_of_mem`,
  `Papers.arxiv_2507_19008.sbWitness_injOn`,
  `Papers.arxiv_2507_19008.existsSbInverse`,
  `Papers.arxiv_2507_19008.existsSbInverse_of_mem`,
  `Papers.arxiv_2507_19008.sbWitness_surjOn`,
  `Papers.arxiv_2507_19008.sbWitness_bijOn`,
  `Papers.arxiv_2507_19008.schroeder_bernstein_acl2`: bijectivity of `sbWitness` from $P$ to
  $Q$.
- `Papers.arxiv_2507_19008.witness_all_chain_categories`: concrete non-degenerate intended-domain
  witness simultaneously exhibiting cyclic, non-stopper, $P$-stopper, and $Q$-stopper components
  on the disjoint sum `Fin 2 ⊕ ℤ ⊕ ℕ ⊕ ℕ`.
- `Papers.arxiv_2507_19008.witness_overlapping_acl2_sets`: concrete non-degenerate intended-domain
  witness on overlapping subsets `Set.univ` and `{n : ℕ | 1 ≤ n}` of `ℕ` certifying both
  stopper polarities and concrete evaluations of `sbWitness`.
- `Papers.arxiv_2507_19008.chainOrder_not_symm_and_not_antisymm`: concrete witness showing
  `ChainOrder` is neither symmetric nor antisymmetric in general.
- `Papers.arxiv_2507_19008.cardinal_le_antisymm_of_schroeder_bernstein`: antisymmetry of
  cardinal inequality deduced from `schroeder_bernstein_informal`.

## Source correspondence

- `formal.tex`:
  - `sb-witness`: `sbWitness`
  - `in-g-imagep-when-in-q-stopper`: `inGImagep_of_inQStopper`
  - `in-f-imagep-when-not-in-q-stopper`: `inFImagep_of_not_inQStopper`
  - `chain=-of-sb-witness`: `chainEq_sbWitness`
  - `q-of-sb-witness-when-p`: `mem_cod_sbWitness_of_mem`
  - `injectivity-of-sb-witness`: `sbWitness_injOn`
  - `exists-sb-inverse`: `existsSbInverse`
  - `surjectivity-of-sb-witness`: `existsSbInverse_of_mem`, `sbWitness_surjOn`, `sbWitness_bijOn`,
    `schroeder_bernstein_acl2`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19008

universe u

section FormalWitness

variable {α : Type u}

/-- Bijective witness function (`sb-witness`): maps `x` to `gInverse Q P g x` when `(true, x)`
lies in a $Q$-stopper, and to `f x` otherwise. -/
noncomputable def sbWitness (P Q : Set α) (f g : α → α) (x : α) : α :=
  by
    classical
    exact if inQStopper P Q f g (chainElem true x) then gInverse Q P g x else f x

/-- Definitional unfolding of `sbWitness`. -/
lemma sbWitness_def (P Q : Set α) (f g : α → α) (x : α) :
    sbWitness P Q f g x =
      (by
        classical
        exact if inQStopper P Q f g (chainElem true x) then gInverse Q P g x else f x) :=
  rfl

/-- Evaluating `sbWitness` when `(true, x)` lies in a $Q$-stopper. -/
lemma sbWitness_of_inQStopper (P Q : Set α) (f g : α → α) {x : α}
    (hx : inQStopper P Q f g (chainElem true x)) :
    sbWitness P Q f g x = gInverse Q P g x := by
  classical
  rw [sbWitness_def]
  split_ifs
  rfl

/-- Evaluating `sbWitness` when `(true, x)` does not lie in a $Q$-stopper. -/
lemma sbWitness_of_not_inQStopper (P Q : Set α) (f g : α → α) {x : α}
    (hx : ¬ inQStopper P Q f g (chainElem true x)) :
    sbWitness P Q f g x = f x := by
  classical
  rw [sbWitness_def]
  split_ifs
  rfl

/-- If `f` maps `P` into `Q`, `g` maps `Q` into `P`, and a `true`-tagged chain element lies in a
$Q$-stopper, its value belongs to the image of `g` (`in-g-imagep-when-in-q-stopper`). -/
theorem inGImagep_of_inQStopper {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    {elem : ChainElem α} (hstop : inQStopper P Q f g elem) (hpol : polarity elem = true) :
    inGImagep Q P g (val elem) := by
  by_contra hnot
  rcases hstop with ⟨hex, hinit_pol⟩
  have hinit_elem : initialp P Q f g elem := by
    rw [initialp_def]
    change elem.1 = true at hpol
    rw [hpol]
    exact hnot
  have hle : chainLe f g (getInitial P Q f g elem) elem := hex.2.2
  have h_eq : getInitial P Q f g elem = elem :=
    (chainLe_of_initialp hf_map hg_map hex.1 hinit_elem).mp hle
  have hpol_init : polarity (getInitial P Q f g elem) = true := by rw [h_eq, hpol]
  exact hinit_pol (by rw [hpol_init])

/-- If `f` maps `P` into `Q`, `g` maps `Q` into `P`, and a valid `false`-tagged chain element does
not lie in a $Q$-stopper, its value belongs to the image of `f`
(`in-f-imagep-when-not-in-q-stopper`). -/
theorem inFImagep_of_not_inQStopper {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    {elem : ChainElem α} (helem : chainElemp P Q elem)
    (hnot_stop : ¬ inQStopper P Q f g elem) (hpol : polarity elem = false) :
    inFImagep P Q f (val elem) := by
  by_contra hnot
  have hinit : initialp P Q f g elem := by
    rw [initialp_def]
    change elem.1 = false at hpol
    split_ifs with h
    · exact False.elim (Bool.false_ne_true (hpol ▸ h))
    · exact hnot
  have hex : existsInitial P Q f g elem := by
    rw [existsInitial_iff_exists]
    exact ⟨elem, helem, hinit, chainLe_refl f g elem⟩
  have heq : getInitial P Q f g elem = elem :=
    (chainLe_of_initialp hf_map hg_map hex.1 hinit).mp hex.2.2
  apply hnot_stop
  refine ⟨hex, ?_⟩
  rw [heq, hpol]
  decide

/-- `sbWitness` preserves chain membership (`chain=-of-sb-witness`) for `x ∈ P` when `f` maps `P`
into `Q` and `g` maps `Q` into `P`. -/
theorem chainEq_sbWitness {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    {x : α} (hx : x ∈ P) :
    chainEq P Q f g (chainElem true x) (chainElem false (sbWitness P Q f g x)) := by
  by_cases hstop : inQStopper P Q f g (chainElem true x)
  · have himg : inGImagep Q P g x := inGImagep_of_inQStopper hf_map hg_map hstop rfl
    have hq_mem : gInverse Q P g x ∈ Q := mem_dom_of_inGImagep himg
    have hgx : g (gInverse Q P g x) = x := g_gInverse_of_inGImagep himg
    rw [sbWitness_of_inQStopper P Q f g hstop]
    rw [chainEq_iff_of_chainElemp ((chainElemp_true_iff P Q x).mpr hx)
      ((chainElemp_false_iff P Q _).mpr hq_mem)]
    refine Or.inr ⟨1, ?_⟩
    simp only [chainSteps_succ, chainStep_false, chainSteps_zero, hgx]
  · rw [sbWitness_of_not_inQStopper P Q f g hstop]
    rw [chainEq_iff_of_chainElemp ((chainElemp_true_iff P Q x).mpr hx)
      ((chainElemp_false_iff P Q _).mpr (hf_map hx))]
    refine Or.inl ⟨1, ?_⟩
    simp only [chainSteps_succ, chainStep_true, chainSteps_zero]

/-- Codomain membership (`q-of-sb-witness-when-p`): if `f` maps `P` into `Q`, `g` maps `Q` into
`P`, and `x ∈ P`, then `sbWitness P Q f g x ∈ Q`. -/
theorem mem_cod_sbWitness_of_mem {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    {x : α} (hx : x ∈ P) :
    sbWitness P Q f g x ∈ Q := by
  by_cases hstop : inQStopper P Q f g (chainElem true x)
  · rw [sbWitness_of_inQStopper P Q f g hstop]
    exact mem_dom_of_inGImagep (inGImagep_of_inQStopper hf_map hg_map hstop rfl)
  · rw [sbWitness_of_not_inQStopper P Q f g hstop]
    exact hf_map hx

/-- `sbWitness` maps `P` into `Q` when `f` maps `P` into `Q` and `g` maps `Q` into `P`. -/
lemma mapsTo_sbWitness {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P) :
    Set.MapsTo (sbWitness P Q f g) P Q :=
  fun _ hx ↦ mem_cod_sbWitness_of_mem hf_map hg_map hx

/-- Injectivity of `sbWitness` on `P` (`injectivity-of-sb-witness`) when `f` maps `P` into `Q`
injectively on `P` and `g` maps `Q` into `P` injectively on `Q`. -/
theorem sbWitness_injOn {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q) :
    Set.InjOn (sbWitness P Q f g) P := by
  intro x hx y hy hxy
  have hqx : sbWitness P Q f g x ∈ Q := mem_cod_sbWitness_of_mem hf_map hg_map hx
  have hqy : sbWitness P Q f g y ∈ Q := mem_cod_sbWitness_of_mem hf_map hg_map hy
  have hcx : chainEq P Q f g (chainElem true x) (chainElem false (sbWitness P Q f g x)) :=
    chainEq_sbWitness hf_map hg_map hx
  have hcy : chainEq P Q f g (chainElem true y) (chainElem false (sbWitness P Q f g y)) :=
    chainEq_sbWitness hf_map hg_map hy
  by_cases hstop_w : inQStopper P Q f g (chainElem false (sbWitness P Q f g x))
  · have hstop_x : inQStopper P Q f g (chainElem true x) :=
      (inQStopper_congr hf_map hg_map hf_inj hg_inj
        ((chainElemp_true_iff P Q x).mpr hx) ((chainElemp_false_iff P Q _).mpr hqx) hcx).mpr hstop_w
    have hstop_wy : inQStopper P Q f g (chainElem false (sbWitness P Q f g y)) := by rwa [← hxy]
    have hstop_y : inQStopper P Q f g (chainElem true y) :=
      (inQStopper_congr hf_map hg_map hf_inj hg_inj
        ((chainElemp_true_iff P Q y).mpr hy) ((chainElemp_false_iff P Q _).mpr hqy) hcy).mpr
        hstop_wy
    have hx_img := inGImagep_of_inQStopper hf_map hg_map hstop_x rfl
    have hy_img := inGImagep_of_inQStopper hf_map hg_map hstop_y rfl
    rw [sbWitness_of_inQStopper P Q f g hstop_x,
      sbWitness_of_inQStopper P Q f g hstop_y] at hxy
    have hgx := g_gInverse_of_inGImagep hx_img
    have hgy := g_gInverse_of_inGImagep hy_img
    calc
      x = g (gInverse Q P g x) := hgx.symm
      _ = g (gInverse Q P g y) := congrArg g hxy
      _ = y := hgy
  · have hnot_x : ¬ inQStopper P Q f g (chainElem true x) := by
      intro hs
      exact hstop_w ((inQStopper_congr hf_map hg_map hf_inj hg_inj
        ((chainElemp_true_iff P Q x).mpr hx) ((chainElemp_false_iff P Q _).mpr hqx) hcx).mp hs)
    have hnot_wy : ¬ inQStopper P Q f g (chainElem false (sbWitness P Q f g y)) := by rwa [← hxy]
    have hnot_y : ¬ inQStopper P Q f g (chainElem true y) := by
      intro hs
      exact hnot_wy ((inQStopper_congr hf_map hg_map hf_inj hg_inj
        ((chainElemp_true_iff P Q y).mpr hy) ((chainElemp_false_iff P Q _).mpr hqy) hcy).mp hs)
    rw [sbWitness_of_not_inQStopper P Q f g hnot_x,
      sbWitness_of_not_inQStopper P Q f g hnot_y] at hxy
    exact hf_inj hx hy hxy

/-- Existence of a `P`-preimage under `sbWitness` (`exists-sb-inverse`). -/
def existsSbInverse (P Q : Set α) (f g : α → α) (x : α) : Prop :=
  ∃ inv : α, inv ∈ P ∧ sbWitness P Q f g inv = x

/-- Definitional unfolding of `existsSbInverse`. -/
lemma existsSbInverse_def (P Q : Set α) (f g : α → α) (x : α) :
    existsSbInverse P Q f g x = ∃ inv : α, inv ∈ P ∧ sbWitness P Q f g inv = x :=
  rfl

/-- Surjectivity of `sbWitness` onto `Q` (`surjectivity-of-sb-witness`) for `x ∈ Q` when `f`
maps `P` into `Q` injectively on `P` and `g` maps `Q` into `P` injectively on `Q`. -/
theorem existsSbInverse_of_mem {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q)
    {x : α} (hx : x ∈ Q) :
    existsSbInverse P Q f g x := by
  by_cases hstop : inQStopper P Q f g (chainElem false x)
  · have hgx_mem : g x ∈ P := hg_map hx
    have hchain : chainEq P Q f g (chainElem false x) (chainElem true (g x)) := by
      rw [chainEq_iff_of_chainElemp ((chainElemp_false_iff P Q x).mpr hx)
        ((chainElemp_true_iff P Q _).mpr hgx_mem)]
      refine Or.inl ⟨1, ?_⟩
      simp only [chainSteps_succ, chainStep_false, chainSteps_zero]
    have hgx_stop : inQStopper P Q f g (chainElem true (g x)) :=
      (inQStopper_congr hf_map hg_map hf_inj hg_inj
        ((chainElemp_false_iff P Q x).mpr hx) ((chainElemp_true_iff P Q _).mpr hgx_mem)
        hchain).mp hstop
    refine ⟨g x, hgx_mem, ?_⟩
    rw [sbWitness_of_inQStopper P Q f g hgx_stop, gInverse_g_of_mem hg_map hg_inj hx]
  · have himg : inFImagep P Q f x :=
      inFImagep_of_not_inQStopper hf_map hg_map ((chainElemp_false_iff P Q x).mpr hx) hstop rfl
    have hfx_mem : fInverse P Q f x ∈ P := mem_dom_of_inFImagep himg
    have hfx_eq : f (fInverse P Q f x) = x := f_fInverse_of_inFImagep himg
    have hchain : chainEq P Q f g (chainElem true (fInverse P Q f x)) (chainElem false x) := by
      rw [chainEq_iff_of_chainElemp ((chainElemp_true_iff P Q _).mpr hfx_mem)
        ((chainElemp_false_iff P Q x).mpr hx)]
      refine Or.inl ⟨1, ?_⟩
      simp only [chainSteps_succ, chainStep_true, chainSteps_zero, hfx_eq]
    have hnot_stop : ¬ inQStopper P Q f g (chainElem true (fInverse P Q f x)) := by
      intro hs
      exact hstop ((inQStopper_congr hf_map hg_map hf_inj hg_inj
        ((chainElemp_true_iff P Q _).mpr hfx_mem) ((chainElemp_false_iff P Q x).mpr hx)
        hchain).mp hs)
    refine ⟨fInverse P Q f x, hfx_mem, ?_⟩
    rw [sbWitness_of_not_inQStopper P Q f g hnot_stop, hfx_eq]

/-- `Set.SurjOn` formulation of surjectivity of `sbWitness` from `P` onto `Q` when `f` maps `P`
into `Q` injectively on `P` and `g` maps `Q` into `P` injectively on `Q`. -/
theorem sbWitness_surjOn {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q) :
    Set.SurjOn (sbWitness P Q f g) P Q :=
  fun _ hx ↦ existsSbInverse_of_mem hf_map hg_map hf_inj hg_inj hx

/-- `Set.BijOn` formulation of the ACL2 formalization: `sbWitness` maps `P` bijectively onto
`Q` when `f` maps `P` into `Q` injectively on `P` and `g` maps `Q` into `P` injectively on
`Q`. -/
theorem sbWitness_bijOn {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q) :
    Set.BijOn (sbWitness P Q f g) P Q :=
  ⟨mapsTo_sbWitness hf_map hg_map,
    sbWitness_injOn hf_map hg_map hf_inj hg_inj,
    sbWitness_surjOn hf_map hg_map hf_inj hg_inj⟩

/-- ACL2-style Schröder–Bernstein theorem on arbitrary predicates `P Q : Set α` and total maps
`f g : α → α` with `f` mapping `P` into `Q` injectively on `P` and `g` mapping `Q` into `P`
injectively on `Q`. -/
theorem schroeder_bernstein_acl2 {P Q : Set α} {f g : α → α}
    (hf_map : Set.MapsTo f P Q) (hg_map : Set.MapsTo g Q P)
    (hf_inj : Set.InjOn f P) (hg_inj : Set.InjOn g Q) :
    ∃ h : α → α, Set.BijOn h P Q :=
  ⟨sbWitness P Q f g, sbWitness_bijOn hf_map hg_map hf_inj hg_inj⟩

end FormalWitness

section IntendedDomainWitnesses

/-- Auxiliary injective map `witnessF` on `Fin 2 ⊕ ℤ ⊕ ℕ ⊕ ℕ` acting as the successor on the
second `ℕ` summand (producing a $Q$-stopper at `0`) and identity elsewhere. -/
private def witnessF : Fin 2 ⊕ ℤ ⊕ ℕ ⊕ ℕ → Fin 2 ⊕ ℤ ⊕ ℕ ⊕ ℕ
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl z) => Sum.inr (Sum.inl z)
  | Sum.inr (Sum.inr (Sum.inl n)) => Sum.inr (Sum.inr (Sum.inl n))
  | Sum.inr (Sum.inr (Sum.inr n)) => Sum.inr (Sum.inr (Sum.inr (n + 1)))

private lemma witnessF_injective : Function.Injective witnessF := by
  intro a b hab
  rcases a with i | (z | (n | n)) <;> rcases b with j | (w | (m | m)) <;>
    dsimp [witnessF] at hab
  · exact congrArg Sum.inl (Sum.inl.inj hab)
  · cases hab
  · cases hab
  · cases hab
  · cases hab
  · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj hab))
  · cases hab
  · cases hab
  · cases hab
  · cases hab
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hab)))
  · cases hab
  · cases hab
  · cases hab
  · cases hab
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr)
      (by have h := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hab)); omega)

/-- Auxiliary injective map `witnessG` on `Fin 2 ⊕ ℤ ⊕ ℕ ⊕ ℕ` witnessing cyclic, $\mathbb{Z}$-chain,
and $P$-stopper components alongside `witnessF`. -/
private def witnessG : Fin 2 ⊕ ℤ ⊕ ℕ ⊕ ℕ → Fin 2 ⊕ ℤ ⊕ ℕ ⊕ ℕ
  | Sum.inl i => Sum.inl (i + 1)
  | Sum.inr (Sum.inl z) => Sum.inr (Sum.inl (z + 1))
  | Sum.inr (Sum.inr (Sum.inl n)) => Sum.inr (Sum.inr (Sum.inl (n + 1)))
  | Sum.inr (Sum.inr (Sum.inr n)) => Sum.inr (Sum.inr (Sum.inr n))

private lemma witnessG_injective : Function.Injective witnessG := by
  intro a b hab
  rcases a with i | (z | (n | n)) <;> rcases b with j | (w | (m | m)) <;>
    dsimp [witnessG] at hab
  · exact congrArg Sum.inl (by revert i j hab; decide)
  · cases hab
  · cases hab
  · cases hab
  · cases hab
  · exact congrArg (Sum.inr ∘ Sum.inl) (by have h := Sum.inl.inj (Sum.inr.inj hab); omega)
  · cases hab
  · cases hab
  · cases hab
  · cases hab
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
      (by have h := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hab)); omega)
  · cases hab
  · cases hab
  · cases hab
  · cases hab
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hab)))

/-- Concrete non-degenerate intended-domain witness simultaneously exhibiting all four chain
categories (a finite cycle, a two-sided non-stopper, a $P$-stopper, and a $Q$-stopper) on a
single injective pair $(f, g) : (\mathrm{Fin}\ 2 \oplus \mathbb{Z} \oplus \mathbb{N} \oplus
\mathbb{N}) \to (\mathrm{Fin}\ 2 \oplus \mathbb{Z} \oplus \mathbb{N} \oplus \mathbb{N})$ together
with the constructed `informalWitness` bijection. -/
theorem witness_all_chain_categories :
    let S := Fin 2 ⊕ ℤ ⊕ ℕ ⊕ ℕ
    ∃ (f : S → S) (g : S → S),
      Function.Injective f ∧ Function.Injective g ∧
      IsCyclicChain f g (chainOf f g (Sum.inl (Sum.inl (0 : Fin 2)))) ∧
      IsNonStopperChain f g (chainOf f g (Sum.inl (Sum.inr (Sum.inl (0 : ℤ))))) ∧
      IsPStopper f g (chainOf f g (Sum.inl (Sum.inr (Sum.inr (Sum.inl (0 : ℕ)))))) ∧
      IsQStopper f g (chainOf f g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0 : ℕ)))))) ∧
      Function.Bijective (informalWitness f g) := by
  intro S
  let f : S → S := witnessF
  let g : S → S := witnessG
  have hf : Function.Injective f := witnessF_injective
  have hg : Function.Injective g := witnessG_injective
  refine ⟨f, g, hf, hg, ?_, ?_, ?_, ?_, informalWitness_bijective hf hg⟩
  · -- Finite cycle of length 4
    rw [isCyclicChain_def, chainOf_eq_funcGraphComp hf hg]
    exact Dynamics.isCycleComponent_funcGraphComp_of_periodic (chainTau_injective hf hg)
      (Dynamics.self_mem_funcGraphComp _ _) (k := 4) (by decide) (by decide)
  · -- Non-stopper on ℤ: two-sided chain extending to all of ℤ
    rw [isNonStopperChain_def, chainOf_eq_funcGraphComp hf hg]
    have hstep_z : ∀ k (x : S ⊕ S),
        (∃ z : ℤ, x = Sum.inl (Sum.inr (Sum.inl z)) ∨
          x = Sum.inr (Sum.inr (Sum.inl z))) →
        ∃ z : ℤ, (chainTau f g)^[k] x = Sum.inl (Sum.inr (Sum.inl z)) ∨
          (chainTau f g)^[k] x = Sum.inr (Sum.inr (Sum.inl z)) := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply']
        rcases ih x hx with ⟨z, hz | hz⟩ <;> rw [hz]
        · exact ⟨z, Or.inr rfl⟩
        · exact ⟨z + 1, Or.inl rfl⟩
    have hpre_z : ∀ k (y : S ⊕ S),
        (∃ z : ℤ, (chainTau f g)^[k] y = Sum.inl (Sum.inr (Sum.inl z)) ∨
          (chainTau f g)^[k] y = Sum.inr (Sum.inr (Sum.inl z))) →
        ∃ z : ℤ, y = Sum.inl (Sum.inr (Sum.inl z)) ∨ y = Sum.inr (Sum.inr (Sum.inl z)) := by
      intro k
      induction k with
      | zero => intro y hy; exact hy
      | succ k ih =>
        intro y hy
        rw [Function.iterate_succ_apply'] at hy
        rcases hy with ⟨z, hz | hz⟩
        · cases hprev : (chainTau f g)^[k] y with
          | inl a => simp [hprev] at hz
          | inr b =>
            rcases b with i | (z' | (n' | n'))
            · simp only [hprev, chainTau_inr, g, witnessG] at hz
              cases Sum.inl.inj hz
            · simp only [hprev, chainTau_inr, g, witnessG] at hz
              have hzz' : z' + 1 = z := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hz))
              exact ih y ⟨z - 1, Or.inr (by rw [hprev, show z' = z - 1 by omega])⟩
            · simp only [hprev, chainTau_inr, g, witnessG] at hz
              cases Sum.inr.inj (Sum.inl.inj hz)
            · simp only [hprev, chainTau_inr, g, witnessG] at hz
              cases Sum.inr.inj (Sum.inl.inj hz)
        · cases hprev : (chainTau f g)^[k] y with
          | inl a =>
            rcases a with i | (z' | (n' | n'))
            · simp only [hprev, chainTau_inl, f, witnessF] at hz
              cases Sum.inr.inj hz
            · simp only [hprev, chainTau_inl, f, witnessF] at hz
              have hzz' : z' = z := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hz))
              exact ih y ⟨z, Or.inl (by rw [hprev, hzz'])⟩
            · simp only [hprev, chainTau_inl, f, witnessF] at hz
              cases Sum.inr.inj (Sum.inr.inj hz)
            · simp only [hprev, chainTau_inl, f, witnessF] at hz
              cases Sum.inr.inj (Sum.inr.inj hz)
          | inr b => simp [hprev] at hz
    have hz_mem : ∀ i ∈ Dynamics.funcGraphComp (chainTau f g)
        (Sum.inl (Sum.inr (Sum.inl (0 : ℤ)))),
        ∃ z : ℤ, i = Sum.inl (Sum.inr (Sum.inl z)) ∨ i = Sum.inr (Sum.inr (Sum.inl z)) := by
      intro i ⟨m, n, hmn⟩
      have hm := hstep_z m _ ⟨0, Or.inl rfl⟩
      rw [hmn] at hm
      exact hpre_z n i hm
    have hz_iter : ∀ (m : ℕ) (b : Bool) (z : ℤ),
        (chainTau f g)^[2 * m] (if b then Sum.inl (Sum.inr (Sum.inl z))
          else Sum.inr (Sum.inr (Sum.inl z))) =
        (if b then Sum.inl (Sum.inr (Sum.inl (z + m)))
          else Sum.inr (Sum.inr (Sum.inl (z + m)))) := by
      intro m b z
      induction m generalizing b z with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply]
        cases b
        · simp only [Bool.false_eq_true, ite_false]
          have h2 : (chainTau f g)^[2] (Sum.inr (Sum.inr (Sum.inl z))) =
              Sum.inr (Sum.inr (Sum.inl (z + 1))) := rfl
          rw [h2]
          simpa only [Bool.false_eq_true, ite_false, Int.natCast_succ, Int.add_assoc,
            Int.add_comm 1 (m : ℤ)] using ih false (z + 1)
        · simp only [ite_true]
          have h2 : (chainTau f g)^[2] (Sum.inl (Sum.inr (Sum.inl z))) =
              Sum.inl (Sum.inr (Sum.inl (z + 1))) := rfl
          rw [h2]
          simpa only [ite_true, Int.natCast_succ, Int.add_assoc,
            Int.add_comm 1 (m : ℤ)] using ih true (z + 1)
    have hz_noper : ∀ i ∈ Dynamics.funcGraphComp (chainTau f g)
        (Sum.inl (Sum.inr (Sum.inl (0 : ℤ)))),
        ¬ ∃ k : ℕ, 0 < k ∧ (chainTau f g)^[k] i = i := by
      intro i hi ⟨k, hk0, hk⟩
      rcases hz_mem i hi with ⟨z, rfl | rfl⟩
      · have heq2 : (chainTau f g)^[2 * k] (Sum.inl (Sum.inr (Sum.inl z))) =
            Sum.inl (Sum.inr (Sum.inl z)) := by
          rw [mul_comm, Function.iterate_mul]
          exact Function.IsFixedPt.iterate hk 2
        have h2 := hz_iter k true z
        simp only [ite_true] at h2
        rw [heq2] at h2
        have hzinj := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h2))
        omega
      · have heq2 : (chainTau f g)^[2 * k] (Sum.inr (Sum.inr (Sum.inl z))) =
            Sum.inr (Sum.inr (Sum.inl z)) := by
          rw [mul_comm, Function.iterate_mul]
          exact Function.IsFixedPt.iterate hk 2
        have h2 := hz_iter k false z
        simp only [Bool.false_eq_true, ite_false] at h2
        rw [heq2] at h2
        have hzinj := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h2))
        omega
    refine Dynamics.isIntChainComponent_funcGraphComp_of_subset_range (chainTau_injective hf hg)
      hz_noper ?_
    intro y hy
    rcases hz_mem y hy with ⟨z, rfl | rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl (z - 1))), by simp [g, witnessG]⟩
    · exact ⟨Sum.inl (Sum.inr (Sum.inl z)), rfl⟩
  · -- P-stopper: `inl (inr (inr (inl 0)))` has no preimage under `g`
    have hp_init : IsInitialElement f g (Sum.inl (Sum.inr (Sum.inr (Sum.inl (0 : ℕ))))) := by
      rintro ⟨x, hx⟩
      rcases x with a | b
      · simp [chainTau_inl] at hx
      · rcases b with i | (z | (n | n))
        · simp only [chainTau_inr, g, witnessG] at hx
          cases Sum.inl.inj hx
        · simp only [chainTau_inr, g, witnessG] at hx
          cases Sum.inr.inj (Sum.inl.inj hx)
        · simp only [chainTau_inr, g, witnessG] at hx
          exact Nat.succ_ne_zero n (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hx))))
        · simp only [chainTau_inr, g, witnessG] at hx
          cases Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hx))
    have hbij : Set.BijOn (fun n : ℕ ↦ (chainTau f g)^[n]
        (Sum.inl (Sum.inr (Sum.inr (Sum.inl (0 : ℕ))))))
        Set.univ (chainOf f g (Sum.inl (Sum.inr (Sum.inr (Sum.inl (0 : ℕ)))))) := by
      rw [chainOf_eq_funcGraphComp hf hg]
      have h_iter : ∀ n : ℕ, (chainTau f g)^[n] (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) =
          if n % 2 = 0 then Sum.inl (Sum.inr (Sum.inr (Sum.inl (n / 2))))
          else Sum.inr (Sum.inr (Sum.inr (Sum.inl (n / 2)))) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          by_cases hn : n % 2 = 0
          · have hn1 : (n + 1) % 2 ≠ 0 := by omega
            have hdiv : (n + 1) / 2 = n / 2 := by omega
            simp only [hn, hn1, hdiv, ite_true, ite_false]
            rfl
          · have hn1 : (n + 1) % 2 = 0 := by omega
            have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
            simp only [hn, hn1, hdiv, ite_true, ite_false]
            rfl
      have hinj : Function.Injective (fun n : ℕ ↦ (chainTau f g)^[n]
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) := by
        intro m n hmn
        dsimp only at hmn
        rw [h_iter m, h_iter n] at hmn
        by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0 <;>
          simp only [hm, hn, ite_true, ite_false] at hmn
        · have := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hmn)))
          omega
        · cases hmn
        · cases hmn
        · have := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hmn)))
          omega
      have h_noper : ∀ i ∈ Dynamics.funcGraphComp (chainTau f g)
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl (0 : ℕ))))),
          ¬ ∃ k : ℕ, 0 < k ∧ (chainTau f g)^[k] i = i := by
        intro i ⟨m, n, hmn⟩ ⟨k, hk0, hk⟩
        have hstep : (chainTau f g)^[m] (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) =
            (chainTau f g)^[m + k] (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) := by
          rw [add_comm m k, Function.iterate_add_apply, hmn, ← Function.iterate_add_apply,
            add_comm k n, Function.iterate_add_apply, hk, ← hmn]
        have heq := hinj hstep
        omega
      have hnat := Dynamics.isNatChainComponent_funcGraphComp_of_not_mem_range
        (chainTau_injective hf hg) h_noper (Dynamics.self_mem_funcGraphComp _ _) hp_init
      rcases hnat with ⟨i₀, hi₀_mem, hi₀_init, hbij₀⟩
      have hi₀_eq : i₀ = Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))) := by
        rw [← chainOf_eq_funcGraphComp hf hg] at hi₀_mem
        exact initialElement_unique hf hg hi₀_mem (mem_chainOf_self f g _) hi₀_init hp_init
      subst hi₀_eq
      exact hbij₀
    refine ⟨⟨Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))), mem_chainOf_self f g _, hp_init, hbij⟩,
      Sum.inr (Sum.inr (Sum.inl 0)), mem_chainOf_self f g _, hp_init⟩
  · -- Q-stopper: `inr (inr (inr (inr 0)))` has no preimage under `f`
    have hq_init : IsInitialElement f g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0 : ℕ))))) := by
      rintro ⟨x, hx⟩
      rcases x with a | b
      · rcases a with i | (z | (n | n))
        · simp only [chainTau_inl, f, witnessF] at hx
          cases Sum.inr.inj hx
        · simp only [chainTau_inl, f, witnessF] at hx
          cases Sum.inr.inj (Sum.inr.inj hx)
        · simp only [chainTau_inl, f, witnessF] at hx
          cases Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hx))
        · simp only [chainTau_inl, f, witnessF] at hx
          exact Nat.succ_ne_zero n (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hx))))
      · simp [chainTau_inr] at hx
    have hbij : Set.BijOn (fun n : ℕ ↦ (chainTau f g)^[n]
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0 : ℕ))))))
        Set.univ (chainOf f g (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0 : ℕ)))))) := by
      rw [chainOf_eq_funcGraphComp hf hg]
      have h_iter : ∀ n : ℕ, (chainTau f g)^[n] (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))) =
          if n % 2 = 0 then Sum.inr (Sum.inr (Sum.inr (Sum.inr (n / 2))))
          else Sum.inl (Sum.inr (Sum.inr (Sum.inr (n / 2)))) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          by_cases hn : n % 2 = 0
          · have hn1 : (n + 1) % 2 ≠ 0 := by omega
            have hdiv : (n + 1) / 2 = n / 2 := by omega
            simp only [hn, hn1, hdiv, ite_true, ite_false]
            rfl
          · have hn1 : (n + 1) % 2 = 0 := by omega
            have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
            simp only [hn, hn1, hdiv, ite_true, ite_false]
            rfl
      have hinj : Function.Injective (fun n : ℕ ↦ (chainTau f g)^[n]
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))) := by
        intro m n hmn
        dsimp only at hmn
        rw [h_iter m, h_iter n] at hmn
        by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0 <;>
          simp only [hm, hn, ite_true, ite_false] at hmn
        · have := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hmn)))
          omega
        · cases hmn
        · cases hmn
        · have := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hmn)))
          omega
      have h_noper : ∀ i ∈ Dynamics.funcGraphComp (chainTau f g)
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0 : ℕ))))),
          ¬ ∃ k : ℕ, 0 < k ∧ (chainTau f g)^[k] i = i := by
        intro i ⟨m, n, hmn⟩ ⟨k, hk0, hk⟩
        have hstep : (chainTau f g)^[m] (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))) =
            (chainTau f g)^[m + k] (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))) := by
          rw [add_comm m k, Function.iterate_add_apply, hmn, ← Function.iterate_add_apply,
            add_comm k n, Function.iterate_add_apply, hk, ← hmn]
        have heq := hinj hstep
        omega
      have hnat := Dynamics.isNatChainComponent_funcGraphComp_of_not_mem_range
        (chainTau_injective hf hg) h_noper (Dynamics.self_mem_funcGraphComp _ _) hq_init
      rcases hnat with ⟨i₀, hi₀_mem, hi₀_init, hbij₀⟩
      have hi₀_eq : i₀ = Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))) := by
        rw [← chainOf_eq_funcGraphComp hf hg] at hi₀_mem
        exact initialElement_unique hf hg hi₀_mem (mem_chainOf_self f g _) hi₀_init hq_init
      subst hi₀_eq
      exact hbij₀
    refine ⟨⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))), mem_chainOf_self f g _, hq_init, hbij⟩,
      Sum.inr (Sum.inr (Sum.inr 0)), mem_chainOf_self f g _, hq_init⟩

/-- Non-vacuous intended-domain witness for the ACL2 formalization on overlapping sets
`P = {n : ℕ | True}` (`Set.univ`) and `Q = {n : ℕ | 1 ≤ n}` (`{0}ᶜ`) with `f n = n + 2` and
`g n = n + 1`: `chainElem true 0` is a $P$-stopper, `chainElem false 1` is a $Q$-stopper,
`sbWitness` satisfies `Set.BijOn`, and `sbWitness P Q f g 2 = 1` whereas
`sbWitness P Q f g 0 = 2`. -/
theorem witness_overlapping_acl2_sets :
    let P : Set ℕ := Set.univ
    let Q : Set ℕ := {n : ℕ | 1 ≤ n}
    let f : ℕ → ℕ := fun n ↦ n + 2
    let g : ℕ → ℕ := fun n ↦ n + 1
    Set.MapsTo f P Q ∧ Set.MapsTo g Q P ∧ Set.InjOn f P ∧ Set.InjOn g Q ∧
      (¬ inQStopper P Q f g (chainElem true 0)) ∧
      inQStopper P Q f g (chainElem false 1) ∧
      inQStopper P Q f g (chainElem true 2) ∧
      Set.BijOn (sbWitness P Q f g) P Q ∧
      sbWitness P Q f g 0 = 2 ∧ sbWitness P Q f g 2 = 1 := by
  intro P Q f g
  have hf_map : Set.MapsTo f P Q := fun n _ ↦ by dsimp [Q, f]; omega
  have hg_map : Set.MapsTo g Q P := fun n _ ↦ Set.mem_univ _
  have hf_inj : Set.InjOn f P := fun a _ b _ hab ↦ by dsimp [f] at hab; omega
  have hg_inj : Set.InjOn g Q := fun a _ b _ hab ↦ by dsimp [g] at hab; omega
  have hnot_img_g0 : ¬ inGImagep Q P g 0 := by
    intro h
    have hq := mem_dom_of_inGImagep h
    have hg0 := g_gInverse_of_inGImagep h
    dsimp [g] at hg0
    omega
  have hinit0 : initialp P Q f g (chainElem true 0) := by
    rw [initialp_true_iff]
    exact hnot_img_g0
  have hnot_q0 : ¬ inQStopper P Q f g (chainElem true 0) := by
    rintro ⟨hex0, hpol0⟩
    have heq : getInitial P Q f g (chainElem true 0) = chainElem true 0 :=
      (chainLe_of_initialp hf_map hg_map hex0.1 hinit0).mp hex0.2.2
    rw [heq] at hpol0
    exact hpol0 rfl
  have hnot_img_f1 : ¬ inFImagep P Q f 1 := by
    intro h
    have hf1 := f_fInverse_of_inFImagep h
    dsimp [f] at hf1
    omega
  have hinit1 : initialp P Q f g (chainElem false 1) := by
    rw [initialp_false_iff]
    exact hnot_img_f1
  have hq1 : inQStopper P Q f g (chainElem false 1) := by
    have hex1 : existsInitial P Q f g (chainElem false 1) := by
      rw [existsInitial_iff_exists]
      exact ⟨chainElem false 1, (chainElemp_false_iff P Q 1).mpr (by dsimp [Q]; omega),
        hinit1, chainLe_refl f g _⟩
    have heq1 : getInitial P Q f g (chainElem false 1) = chainElem false 1 :=
      (chainLe_of_initialp hf_map hg_map hex1.1 hinit1).mp hex1.2.2
    refine ⟨hex1, ?_⟩
    rw [heq1]
    decide
  have hchain12 : chainEq P Q f g (chainElem false 1) (chainElem true 2) := by
    rw [chainEq_iff_of_chainElemp ((chainElemp_false_iff P Q 1).mpr (by dsimp [Q]; omega))
      ((chainElemp_true_iff P Q 2).mpr (Set.mem_univ 2))]
    refine Or.inl ⟨1, ?_⟩
    simp only [chainSteps_succ, chainStep_false, chainSteps_zero]
    rfl
  have hq2 : inQStopper P Q f g (chainElem true 2) :=
    (inQStopper_congr hf_map hg_map hf_inj hg_inj
      ((chainElemp_false_iff P Q 1).mpr (by dsimp [Q]; omega))
      ((chainElemp_true_iff P Q 2).mpr (Set.mem_univ 2)) hchain12).mp hq1
  have hsb0 : sbWitness P Q f g 0 = 2 := by
    rw [sbWitness_of_not_inQStopper P Q f g hnot_q0]
  have hsb2 : sbWitness P Q f g 2 = 1 := by
    rw [sbWitness_of_inQStopper P Q f g hq2]
    exact gInverse_g_of_mem hg_map hg_inj (show (1 : ℕ) ∈ Q by dsimp [Q]; omega)
  exact ⟨hf_map, hg_map, hf_inj, hg_inj, hnot_q0, hq1, hq2,
    sbWitness_bijOn hf_map hg_map hf_inj hg_inj, hsb0, hsb2⟩

/-- `ChainOrder` is neither symmetric nor antisymmetric in general (`informal.tex`, Section 2.1):
on a $P$-stopper it fails symmetry, while on a finite cycle it fails antisymmetry. -/
theorem chainOrder_not_symm_and_not_antisymm :
    let S := Fin 2 ⊕ ℤ ⊕ ℕ ⊕ ℕ
    ∃ (f : S → S) (g : S → S),
      Function.Injective f ∧ Function.Injective g ∧
      (∃ x y : S ⊕ S, ChainOrder f g x y ∧ ¬ ChainOrder f g y x) ∧
      (∃ x y : S ⊕ S, ChainOrder f g x y ∧ ChainOrder f g y x ∧ x ≠ y) := by
  intro S
  refine ⟨witnessF, witnessG, witnessF_injective, witnessG_injective, ?_, ?_⟩
  · -- Failure of symmetry on the P-stopper at `inl (inr (inr (inl 0)))`
    let x₀ : S ⊕ S := Sum.inl (Sum.inr (Sum.inr (Sum.inl (0 : ℕ))))
    let y₀ : S ⊕ S := Sum.inr (Sum.inr (Sum.inr (Sum.inl (0 : ℕ))))
    refine ⟨x₀, y₀, (chainOrder_iff_exists_iterate witnessF witnessG x₀ y₀).mpr ⟨1, rfl⟩, ?_⟩
    rw [chainOrder_iff_exists_iterate]
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact Sum.inr_ne_inl hn
    | succ n =>
      rw [Function.iterate_succ_apply'] at hn
      rcases hprev : (chainTau witnessF witnessG)^[n] y₀ with a | b
      · simp [hprev] at hn
      · rcases b with i | (z | (m | m))
        · simp only [hprev, chainTau_inr, witnessG, x₀] at hn
          cases Sum.inl.inj hn
        · simp only [hprev, chainTau_inr, witnessG, x₀] at hn
          cases Sum.inr.inj (Sum.inl.inj hn)
        · simp only [hprev, chainTau_inr, witnessG, x₀] at hn
          have := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hn)))
          omega
        · simp only [hprev, chainTau_inr, witnessG, x₀] at hn
          cases Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hn))
  · -- Failure of antisymmetry on the 4-cycle at `inl (inl 0)` and `inr (inl 0)`
    let x₁ : S ⊕ S := Sum.inl (Sum.inl (0 : Fin 2))
    let y₁ : S ⊕ S := Sum.inr (Sum.inl (0 : Fin 2))
    refine ⟨x₁, y₁,
      (chainOrder_iff_exists_iterate witnessF witnessG x₁ y₁).mpr ⟨1, rfl⟩,
      (chainOrder_iff_exists_iterate witnessF witnessG y₁ x₁).mpr ⟨3, rfl⟩,
      Sum.inl_ne_inr⟩

/-- Antisymmetry of cardinal inequality deduced directly from `schroeder_bernstein_informal`
(`schroeder-bernstein.tex`, Abstract). -/
theorem cardinal_le_antisymm_of_schroeder_bernstein {P : Type u} {Q : Type u}
    (hPQ : Cardinal.mk P ≤ Cardinal.mk Q) (hQP : Cardinal.mk Q ≤ Cardinal.mk P) :
    Cardinal.mk P = Cardinal.mk Q := by
  rw [Cardinal.le_def] at hPQ hQP
  rcases hPQ with ⟨⟨f, hf⟩⟩
  rcases hQP with ⟨⟨g, hg⟩⟩
  rcases schroeder_bernstein_informal hf hg with ⟨h, hh⟩
  exact Cardinal.eq.mpr ⟨Equiv.ofBijective h hh⟩

end IntendedDomainWitnesses

end Papers.arxiv_2507_19008
