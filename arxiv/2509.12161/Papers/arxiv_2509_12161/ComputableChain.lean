module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Eduard Schesler, "A branch
   group with unsolvable conjugacy problem", arXiv:2509.12161, https://arxiv.org/abs/2509.12161v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12161.TildeAut
public import PaperLib.Computability.EffectiveAlgebra.ResiduallyFinite

/-!
# Computable Residual Chains and Effective Finite Quotients (`arXiv:2509.12161v2`)

Formalizes Section 2 and Section 4.1 of
Alex Bishop and Eduard Schesler, *A branch group with unsolvable conjugacy problem*
(`arXiv:2509.12161v2`).

## Main declarations

- `Papers.arxiv_2509_12161.wordSetW`, `wordsUpTo`, `primrec_wordsUpTo`, `mem_wordsUpTo_iff`
- `computableChain`, `wordLength_gt_of_mem_computableChain`
- `qSize`, `qMul`, `qGen`, `qInv`, `qEquiv`, `alphaEquiv`, `phiPermList`, `psiPermList`
- `computable_separation_of_isEFRFPlus`, `solvableWordProblem_of_isEFRFPlus`,
  `computable_quotientHom_of_isEFRFPlus`, `exists_computable_chain_with_Y`

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2509.12161v2`), Section 2 and
  Section 4.1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_12161

public section

/-! ### 1. Section 2 Bridges and Computable Word Enumeration -/

/-- The set $W_n$ of words of length at most $n$ over the generators representing nontrivial
elements of $G$ (`\eqref{eq:word-set-W_n}`). -/
def wordSetW {G : Type*} [Group G] {n₀ : ℕ} (φG : FreeGroup (Fin n₀) →* G) (n : ℕ) :
    Set (FreeGroup (Fin n₀)) :=
  { w | φG w ≠ 1 ∧ w.toWord.length ≤ n }

theorem wordSetW_def {G : Type*} [Group G] {n₀ : ℕ} (φG : FreeGroup (Fin n₀) →* G) (n : ℕ) :
    wordSetW φG n = { w | φG w ≠ 1 ∧ w.toWord.length ≤ n } := by
  rfl

@[simp]
theorem mem_wordSetW_iff {G : Type*} [Group G] {n₀ : ℕ} {φG : FreeGroup (Fin n₀) →* G}
    {n : ℕ} {w : FreeGroup (Fin n₀)} :
    w ∈ wordSetW φG n ↔ φG w ≠ 1 ∧ w.toWord.length ≤ n :=
  Iff.rfl

/-- Bridge to `\label{def:eff-res-fin}` and `\label{lem:computable-homos}`: every recursively
presented $\mathrm{EFRF}^+$ group admits a total computable separator map `F` returning `none`
on the kernel and a valid `Group.IsPermSeparator` off the kernel. -/
theorem computable_separation_of_isEFRFPlus {G : Type*} [Group G]
    (hE : Group.IsEFRFPlus G) (hR : Group.IsRecursivelyPresented G) {n₀ : ℕ}
    {φG : FreeGroup (Fin n₀) →* G} (hφG : Function.Surjective φG) :
    ∃ F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)), Computable F ∧
      (∀ w, F w = none ↔ φG w = 1) ∧
      (∀ w p, F w = some p → Group.IsPermSeparator φG w p) :=
  Group.IsEFRFPlus.exists_computable_separation_of_isRecursivelyPresented hE hR hφG

/-- Bridge to `\label{cor:computable-wp}`: every recursively presented $\mathrm{EFRF}^+$ group
has solvable word problem. -/
theorem solvableWordProblem_of_isEFRFPlus {G : Type*} [Group G]
    (hE : Group.IsEFRFPlus G) (hR : Group.IsRecursivelyPresented G) :
    Group.HasSolvableWordProblem G :=
  Group.IsEFRFPlus.hasSolvableWordProblem_of_isRecursivelyPresented hE hR

private def signedGens (n₀ : ℕ) : List (Fin n₀ × Bool) :=
  (List.finRange n₀).flatMap fun i ↦ [(i, true), (i, false)]

private lemma mem_signedGens {n₀ : ℕ} (a : Fin n₀ × Bool) : a ∈ signedGens n₀ := by
  simp only [signedGens, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨a.1, by rcases a with ⟨i, _ | _⟩ <;> simp⟩

private def rawWordsUpTo (n₀ : ℕ) : ℕ → List (List (Fin n₀ × Bool))
  | 0 => [[]]
  | m + 1 => [] :: (signedGens n₀).flatMap fun a ↦ (rawWordsUpTo n₀ m).map (a :: ·)

/-- Computable enumeration of all reduced words in `FreeGroup (Fin n₀)` of length at most `m`. -/
def wordsUpTo (n₀ m : ℕ) : List (FreeGroup (Fin n₀)) :=
  (rawWordsUpTo n₀ m).map FreeGroup.mk

private lemma mem_rawWordsUpTo_of_length_le (n₀ m : ℕ) :
    ∀ {l : List (Fin n₀ × Bool)}, l.length ≤ m → l ∈ rawWordsUpTo n₀ m := by
  induction m with
  | zero => intro l hl; rw [Nat.le_zero, List.length_eq_zero_iff] at hl; simp [rawWordsUpTo, hl]
  | succ m ih =>
    rintro (_ | ⟨a, tl⟩) hl
    · simp [rawWordsUpTo]
    · simp only [rawWordsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨a, mem_signedGens a, tl, ih (by simpa using hl), rfl⟩

private lemma length_le_of_mem_rawWordsUpTo (n₀ m : ℕ) :
    ∀ {l : List (Fin n₀ × Bool)}, l ∈ rawWordsUpTo n₀ m → l.length ≤ m := by
  induction m with
  | zero => intro l hl; simp only [rawWordsUpTo, List.mem_singleton] at hl; simp [hl]
  | succ m ih =>
    intro l hl
    simp only [rawWordsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map] at hl
    rcases hl with rfl | ⟨_, -, tl, htl, rfl⟩
    · simp
    · exact Nat.succ_le_succ (ih htl)

private lemma length_reduce_le {α : Type*} [DecidableEq α] :
    ∀ (l : List (α × Bool)), (FreeGroup.reduce l).length ≤ l.length
  | [] => by simp
  | [x] => by simp
  | a :: b :: L => by
    have ih1 := length_reduce_le (b :: L)
    rw [FreeGroup.reduce.cons]
    cases hred : FreeGroup.reduce (b :: L) with
    | nil => simp
    | cons c tl =>
      rw [hred] at ih1; dsimp only
      split_ifs <;> simp only [List.length_cons] at ih1 ⊢ <;> omega

theorem mem_wordsUpTo_of_length_le {n₀ m : ℕ} {w : FreeGroup (Fin n₀)}
    (hw : w.toWord.length ≤ m) : w ∈ wordsUpTo n₀ m :=
  List.mem_map.mpr ⟨w.toWord, mem_rawWordsUpTo_of_length_le n₀ m hw, FreeGroup.mk_toWord⟩

theorem length_toWord_le_of_mem_wordsUpTo {n₀ m : ℕ} {w : FreeGroup (Fin n₀)}
    (hw : w ∈ wordsUpTo n₀ m) : w.toWord.length ≤ m := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
  rw [FreeGroup.toWord_mk]
  exact (length_reduce_le l).trans (length_le_of_mem_rawWordsUpTo n₀ m hl)

@[simp]
theorem mem_wordsUpTo_iff {n₀ m : ℕ} {w : FreeGroup (Fin n₀)} :
    w ∈ wordsUpTo n₀ m ↔ w.toWord.length ≤ m :=
  ⟨length_toWord_le_of_mem_wordsUpTo, mem_wordsUpTo_of_length_le⟩

theorem wordsUpTo_mono {n₀ m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    wordsUpTo n₀ m₁ ⊆ wordsUpTo n₀ m₂ :=
  fun _ hw ↦ mem_wordsUpTo_of_length_le ((length_toWord_le_of_mem_wordsUpTo hw).trans h)

theorem primrec_wordsUpTo (n₀ : ℕ) : Primrec (wordsUpTo n₀) := by
  let step : List (List (Fin n₀ × Bool)) → List (List (Fin n₀ × Bool)) :=
    fun acc ↦ [] :: (signedGens n₀).flatMap fun a ↦ acc.map (a :: ·)
  have hstep : Primrec step :=
    Primrec.list_cons.comp (Primrec.const [])
      (Primrec.list_flatMap (Primrec.const (signedGens n₀))
        (Primrec.list_map Primrec.fst
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)
  have hraw : Primrec (rawWordsUpTo n₀) := by
    refine (Primrec.nat_rec' Primrec.id (Primrec.const ([[]] : List (List (Fin n₀ × Bool))))
      (hstep.comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun m ↦ ?_
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg step ih
  exact (Primrec.list_map hraw (FreeGroup.primrec_mk.comp Primrec.snd).to₂).of_eq fun _ ↦ rfl

theorem computable_wordsUpTo (n₀ : ℕ) : Computable (wordsUpTo n₀) :=
  (primrec_wordsUpTo n₀).to_comp

/-! ### 2. Computable Residual Chain and Lower Bound on Word Length -/

private noncomputable def sepKernel {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p)
    (w : FreeGroup (Fin n₀)) : Subgroup G :=
  if hw : (F w).isSome then
    (Classical.choose ((hF_sep w _ (Option.some_get hw).symm).exists_monoidHom hφG)).ker
  else ⊤

private lemma sepKernel_spec {G : Type*} [Group G] {n₀ : ℕ}
    {φG : FreeGroup (Fin n₀) →* G} {hφG : Function.Surjective φG}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))}
    {hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p}
    {w : FreeGroup (Fin n₀)} {p : ℕ × (Fin n₀ → List ℕ)} (hw : F w = some p) :
    φG w ∉ sepKernel φG hφG F hF_sep w ∧ ∀ u : FreeGroup (Fin n₀),
      φG u ∈ sepKernel φG hφG F hF_sep w ↔
        FreeGroup.lift (fun i ↦ (Equiv.Perm.decodeFinList p.1 (p.2 i)).getD 1) u = 1 := by
  have hsome : (F w).isSome := by simp [hw]
  have hget : (F w).get hsome = p := Option.some.inj ((Option.some_get hsome).trans hw)
  have hspec := Classical.choose_spec
    ((hF_sep w _ (Option.some_get hsome).symm).exists_monoidHom hφG)
  have hker : sepKernel φG hφG F hF_sep w =
      (Classical.choose ((hF_sep w _ (Option.some_get hsome).symm).exists_monoidHom hφG)).ker := by
    simp only [sepKernel, hsome, ↓reduceDIte]
  refine ⟨by rw [hker, MonoidHom.mem_ker]; exact hspec.1, fun u ↦ ?_⟩
  rw [hker, MonoidHom.mem_ker, hspec.2 u, hget]

private def sepWords {n₀ : ℕ}
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))) (n : ℕ) :
    List (FreeGroup (Fin n₀)) :=
  (wordsUpTo n₀ (n + 1)).filter fun w ↦ (F w).isSome

/-- Residual chain `(N_n)` built from a total computable separator `F` by intersecting kernels
of separating permutation homomorphisms on words of length `≤ n + 1` (0-based `n` matches `n + 1`
in the paper). -/
noncomputable def computableChain {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) :
    ResidualChain G where
  N n := ⨅ w : {w : FreeGroup (Fin n₀) // w ∈ sepWords F n}, sepKernel φG hφG F hF_sep w.1
  antitone' n g hg := by
    rw [Subgroup.mem_iInf] at hg ⊢
    intro ⟨w, hw⟩
    simp only [sepWords, List.mem_filter] at hw
    exact hg ⟨w, List.mem_filter.mpr ⟨wordsUpTo_mono (Nat.le_succ _) hw.1, hw.2⟩⟩
  normal' n := Subgroup.normal_iInf_normal fun w ↦ by
    dsimp only [sepKernel]; split_ifs <;> infer_instance
  finiteIndex n := by
    have : Finite {w : FreeGroup (Fin n₀) // w ∈ sepWords F n} :=
      (sepWords F n).finite_toSet.to_subtype
    exact Subgroup.finiteIndex_iInf fun w ↦ by
      dsimp only [sepKernel]; split_ifs
      · exact Subgroup.finiteIndex_ker _
      · infer_instance
  iInf_eq_bot' := by
    rw [eq_bot_iff]; intro g hg
    obtain ⟨w, rfl⟩ := hφG g
    rw [Subgroup.mem_bot]; by_contra hw1
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp fun hn ↦ hw1 ((hF_none w).mp hn)
    have hmem : w ∈ sepWords F w.toWord.length := by
      simp only [sepWords, List.mem_filter, mem_wordsUpTo_iff, hp, Option.isSome_some, and_true]
      omega
    exact (sepKernel_spec hp).1
      ((Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hg) w.toWord.length)) ⟨w, hmem⟩)

theorem mem_computableChain_iff {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p)
    (n : ℕ) (u : FreeGroup (Fin n₀)) :
    φG u ∈ (computableChain φG hφG F hF_none hF_sep).N n ↔
      ∀ w ∈ wordsUpTo n₀ (n + 1), ∀ p, F w = some p →
        FreeGroup.lift (fun i ↦ (Equiv.Perm.decodeFinList p.1 (p.2 i)).getD 1) u = 1 := by
  change (φG u ∈ ⨅ w : {w : FreeGroup (Fin n₀) // w ∈ sepWords F n},
    sepKernel φG hφG F hF_sep w.1) ↔ _
  rw [Subgroup.mem_iInf]
  refine ⟨fun h w hw p hp ↦ ((sepKernel_spec hp).2 u).mp (h ⟨w, by simp [sepWords, hw, hp]⟩),
    fun h ⟨w, hw⟩ ↦ ?_⟩
  simp only [sepWords, List.mem_filter, Option.isSome_iff_exists] at hw
  obtain ⟨hw_mem, p, hp⟩ := hw
  exact ((sepKernel_spec hp).2 u).mpr (h w hw_mem p hp)

/-- Item (2) of `\label{lem:computable-chain-with-Y}`: any element in `N_n` represented by a word
of length `≤ n + 1` is trivial (nontrivial elements of `N_n` have word length `> n + 1`). -/
theorem wordLength_gt_of_mem_computableChain {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p)
    {n : ℕ} {w : FreeGroup (Fin n₀)} (hlen : w.toWord.length ≤ n + 1)
    (hmem : φG w ∈ (computableChain φG hφG F hF_none hF_sep).N n) :
    φG w = 1 := by
  by_contra hne1
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp fun hn ↦ hne1 ((hF_none w).mp hn)
  have hlift := (mem_computableChain_iff φG hφG F hF_none hF_sep n w).mp hmem w
    (mem_wordsUpTo_of_length_le hlen) p hp
  obtain ⟨σ, hσ, -, hwn⟩ := Group.isPermSeparator_iff.mp (hF_sep w p hp)
  have hσ_eq : (fun i ↦ (Equiv.Perm.decodeFinList p.1 (p.2 i)).getD 1) = σ := by
    funext i; simp [hσ i]
  exact hwn (hσ_eq ▸ hlift)

/-! ### 3. Block-Sum Embedding, Subgroup Closure, and Quotient Tables -/

private lemma computable_list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).map (g a) := by
  let step : α → ℕ × List σ → List σ := fun a p ↦
    Option.casesOn ((f a)[p.1]?) p.2 fun b ↦ p.2 ++ [g a b]
  have hstep : Computable₂ step :=
    (Computable.option_casesOn
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (Computable.list_concat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (hg.comp (Computable.fst.comp Computable.fst) Computable.snd)).to₂).to₂
  refine (Computable.nat_rec (Computable.list_length.comp hf)
    (Computable.const ([] : List σ)) hstep).of_eq fun a ↦ ?_
  have htake : ∀ k ≤ (f a).length,
      Nat.rec ([] : List σ) (fun y IH ↦ step a (y, IH)) k = ((f a).take k).map (g a) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      change step a (k, Nat.rec ([] : List σ) (fun y IH ↦ step a (y, IH)) k) = _
      rw [ih (Nat.le_of_lt hk)]; dsimp only [step]; rw [List.getElem?_eq_getElem hk]
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton]
  rw [htake (f a).length le_rfl, List.take_length]

private def sepPairs {n₀ : ℕ}
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))) (n : ℕ) :
    List (ℕ × (Fin n₀ → List ℕ)) :=
  (wordsUpTo n₀ (n + 1)).filterMap F

private lemma computable_sepPairs {n₀ : ℕ}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))} (hF : Computable F) :
    Computable (sepPairs F) := by
  have hmap := computable_list_map ((computable_wordsUpTo n₀).comp Computable.succ)
    (hF.comp Computable.snd).to₂
  have hflat : Primrec fun l : List (Option (ℕ × (Fin n₀ → List ℕ))) ↦ l.flatMap Option.toList :=
    Primrec.list_flatMap Primrec.id (Primrec.optionToList.comp Primrec.snd).to₂
  refine (hflat.to_comp.comp hmap).of_eq fun n ↦ ?_
  dsimp only [sepPairs]
  induction wordsUpTo n₀ (n + 1) with
  | nil => rfl
  | cons w ws ih => cases h : F w <;> simp [h, ih]

private def totalDegree {n₀ : ℕ} : List (ℕ × (Fin n₀ → List ℕ)) → ℕ
  | [] => 0
  | p :: ps => p.1 + totalDegree ps

private lemma primrec_totalDegree (n₀ : ℕ) :
    Primrec (totalDegree : List (ℕ × (Fin n₀ → List ℕ)) → ℕ) := by
  have hsum : ∀ l : List (ℕ × (Fin n₀ → List ℕ)), (l.map Prod.fst).sum = totalDegree l := by
    intro l; induction l with | nil => rfl | cons p ps ih => simp [totalDegree, ih]
  refine (((Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).comp
    (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂))).of_eq fun l ↦ ?_
  rw [← hsum l, List.sum_eq_foldl]; rfl

private def blockGenList (n₀ : ℕ) (i : Fin n₀) (ps : List (ℕ × (Fin n₀ → List ℕ))) : List ℕ :=
  ps.reverse.foldl (fun acc p ↦ p.2 i ++ acc.map (· + p.1)) []

private lemma blockGenList_cons (n₀ : ℕ) (i : Fin n₀) (p : ℕ × (Fin n₀ → List ℕ))
    (ps : List (ℕ × (Fin n₀ → List ℕ))) :
    blockGenList n₀ i (p :: ps) = p.2 i ++ (blockGenList n₀ i ps).map (· + p.1) := by
  simp [blockGenList]

private lemma primrec₂_blockGenList (n₀ : ℕ) :
    Primrec₂ (fun (i : Fin n₀) (ps : List (ℕ × (Fin n₀ → List ℕ))) ↦ blockGenList n₀ i ps) :=
  Primrec.list_foldl (Primrec.list_reverse.comp Primrec.snd) (Primrec.const [])
    (Primrec.list_append.comp
      (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst))
      (Primrec.list_map (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_add.comp Primrec.snd
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂)).to₂

private def blockPerm {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (k + m)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ τ)

private def blockMulHom (k m : ℕ) :
    Equiv.Perm (Fin k) × Equiv.Perm (Fin m) →* Equiv.Perm (Fin (k + m)) where
  toFun p := blockPerm p.1 p.2
  map_one' := by ext j; simp [blockPerm, Equiv.permCongr_apply]
  map_mul' p q := by ext j; simp [blockPerm, Equiv.permCongr_apply, Equiv.Perm.mul_apply]

private lemma blockMulHom_injective (k m : ℕ) : Function.Injective (blockMulHom k m) := by
  intro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
  have hsum := (Equiv.permCongr finSumFinEquiv).injective h
  refine Prod.ext (by ext i : 1; simpa using Equiv.Perm.congr_fun hsum (Sum.inl i))
    (by ext i : 1; simpa using Equiv.Perm.congr_fun hsum (Sum.inr i))

private lemma encodeFinList_blockPerm {k m : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.encodeFinList (blockPerm σ τ) =
      Equiv.Perm.encodeFinList σ ++ (Equiv.Perm.encodeFinList τ).map (· + k) := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [Equiv.Perm.getElem_encodeFinList]
  by_cases hjk : j < k
  · rw [List.getElem_append_left (by simp [hjk]), Equiv.Perm.getElem_encodeFinList]
    have hcast : (⟨j, Equiv.Perm.length_encodeFinList (blockPerm σ τ) ▸ hj⟩ : Fin (k + m)) =
        finSumFinEquiv (Sum.inl ⟨j, hjk⟩) := Fin.ext rfl
    dsimp only [blockPerm, Equiv.permCongr_apply]
    rw [hcast, Equiv.symm_apply_apply]; simp
  · have hk_le : k ≤ j := Nat.le_of_not_lt hjk
    have hjm : j - k < m := by
      have : j < k + m := by simpa using hj
      omega
    rw [List.getElem_append_right (by simp [hk_le])]
    simp only [Equiv.Perm.length_encodeFinList, List.getElem_map, Equiv.Perm.getElem_encodeFinList]
    have hmk : (⟨j, Equiv.Perm.length_encodeFinList (blockPerm σ τ) ▸ hj⟩ : Fin (k + m)) =
        finSumFinEquiv (Sum.inr ⟨j - k, hjm⟩) := Fin.ext (by simp [Nat.add_sub_cancel' hk_le])
    dsimp only [blockPerm, Equiv.permCongr_apply]
    rw [hmk, Equiv.symm_apply_apply]; simp [add_comm]

private noncomputable def blockLiftHom {n₀ : ℕ} :
    ∀ (pairs : List (ℕ × (Fin n₀ → List ℕ))),
      (∀ p ∈ pairs, ∀ i : Fin n₀, (Equiv.Perm.decodeFinList p.1 (p.2 i)).isSome) →
      FreeGroup (Fin n₀) →* Equiv.Perm (Fin (totalDegree pairs))
  | [], _ => 1
  | p :: ps, hp =>
    let σ : Fin n₀ → Equiv.Perm (Fin p.1) := fun i ↦
      (Equiv.Perm.decodeFinList p.1 (p.2 i)).get (hp p List.mem_cons_self i)
    (blockMulHom p.1 (totalDegree ps)).comp ((FreeGroup.lift σ).prod
      (blockLiftHom ps fun q hq ↦ hp q (List.mem_cons_of_mem p hq)))

private lemma encodeFinList_blockLiftHom_of {n₀ : ℕ} :
    ∀ (pairs : List (ℕ × (Fin n₀ → List ℕ)))
      (hp : ∀ p ∈ pairs, ∀ i : Fin n₀, (Equiv.Perm.decodeFinList p.1 (p.2 i)).isSome)
      (i : Fin n₀),
      Equiv.Perm.encodeFinList (blockLiftHom pairs hp (FreeGroup.of i)) = blockGenList n₀ i pairs
  | [], _, _ => by
    dsimp only [blockLiftHom]
    rw [MonoidHom.one_apply, Equiv.Perm.encodeFinList_one]; rfl
  | p :: ps, hp, i => by
    have ih := encodeFinList_blockLiftHom_of ps (fun q hq ↦ hp q (List.mem_cons_of_mem p hq)) i
    have hhead : Equiv.Perm.encodeFinList
        ((Equiv.Perm.decodeFinList p.1 (p.2 i)).get (hp p List.mem_cons_self i)) = p.2 i :=
      Equiv.Perm.decodeFinList_eq_some_iff.mp (by simp)
    change Equiv.Perm.encodeFinList
        (blockPerm ((Equiv.Perm.decodeFinList p.1 (p.2 i)).get (hp p List.mem_cons_self i))
          (blockLiftHom ps (fun q hq ↦ hp q (List.mem_cons_of_mem p hq)) (FreeGroup.of i))) = _
    rw [encodeFinList_blockPerm, hhead, ih, blockGenList_cons]

private lemma blockLiftHom_eq_one_iff {n₀ : ℕ} :
    ∀ (pairs : List (ℕ × (Fin n₀ → List ℕ)))
      (hp : ∀ p ∈ pairs, ∀ i : Fin n₀, (Equiv.Perm.decodeFinList p.1 (p.2 i)).isSome)
      (u : FreeGroup (Fin n₀)),
      blockLiftHom pairs hp u = 1 ↔
        ∀ p ∈ pairs, FreeGroup.lift
          (fun i ↦ (Equiv.Perm.decodeFinList p.1 (p.2 i)).getD 1) u = 1
  | [], _, _ => by simp [blockLiftHom]
  | p :: ps, hp, u => by
    have ih := blockLiftHom_eq_one_iff ps (fun q hq ↦ hp q (List.mem_cons_of_mem p hq)) u
    change blockMulHom p.1 (totalDegree ps) _ = 1 ↔ _
    rw [← map_one (blockMulHom p.1 (totalDegree ps)), (blockMulHom_injective _ _).eq_iff,
      Prod.ext_iff, MonoidHom.prod_apply]
    have hget : (fun i ↦ (Equiv.Perm.decodeFinList p.1 (p.2 i)).get (hp p List.mem_cons_self i)) =
        (fun i ↦ (Equiv.Perm.decodeFinList p.1 (p.2 i)).getD 1) := by
      funext i; rw [Option.get_eq_getD]
    simp only [List.mem_cons, forall_eq_or_imp, hget]
    exact and_congr Iff.rfl ih

private def addFresh (acc : List (List ℕ)) (x : List ℕ) : List (List ℕ) :=
  if x ∈ acc then acc else acc ++ [x]

private lemma primrec₂_addFresh : Primrec₂ addFresh :=
  (Primrec.ite ((PrimrecRel.exists_mem_list Primrec.eq.primrecRel).of_eq fun acc x ↦ by
    simp [eq_comm]) Primrec.fst (Primrec.list_concat.comp Primrec.fst Primrec.snd)).to₂

private lemma head?_foldl_addFresh (xs acc : List (List ℕ)) {h : List ℕ}
    (hh : acc.head? = some h) : (xs.foldl addFresh acc).head? = some h := by
  induction xs generalizing acc with
  | nil => exact hh
  | cons x xs ih =>
    apply ih; dsimp only [addFresh]; split_ifs
    · exact hh
    · cases acc with | nil => cases hh | cons _ _ => simpa using hh

private lemma mem_foldl_addFresh (xs acc : List (List ℕ)) (y : List ℕ) :
    y ∈ xs.foldl addFresh acc ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]; dsimp only [addFresh]; split_ifs with hx
    · simp only [List.mem_cons]; refine ⟨?_, ?_⟩
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hx
        · exact Or.inr h
    · simp only [List.mem_append, List.mem_cons]; tauto

private lemma nodup_foldl_addFresh (xs acc : List (List ℕ)) (hnd : acc.Nodup) :
    (xs.foldl addFresh acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact hnd
  | cons x xs ih =>
    apply ih; dsimp only [addFresh]; split_ifs with hx
    · exact hnd
    · exact hnd.append (List.nodup_singleton x) fun _ _ hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb; exact hx ‹_›

private lemma length_lt_foldl_addFresh {xs acc : List (List ℕ)} (hnd : acc.Nodup)
    {x : List ℕ} (hx1 : x ∈ xs) (hx2 : x ∉ acc) :
    acc.length < (xs.foldl addFresh acc).length := by
  have hnd' := nodup_foldl_addFresh xs acc hnd
  rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hnd']
  refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [List.mem_toFinset, mem_foldl_addFresh] at hy ⊢; exact Or.inl hy
  · exact hx2 (List.mem_toFinset.mp (hsub (by simp [mem_foldl_addFresh, hx1])))

private def closureStep (M : ℕ) (gens L : List (List ℕ)) : List (List ℕ) :=
  (gens ++ L.map (Equiv.Perm.invFinList M) ++
    L.flatMap fun x ↦ L.map (Equiv.Perm.compFinList x)).foldl addFresh L

private lemma primrec_closureStep :
    Primrec fun q : (ℕ × List (List ℕ)) × List (List ℕ) ↦ closureStep q.1.1 q.1.2 q.2 :=
  Primrec.list_foldl
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_map Primrec.snd
          (Equiv.Perm.primrec₂_invFinList.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            Primrec.snd).to₂))
      (Primrec.list_flatMap Primrec.snd
        (Primrec.list_map (Primrec.snd.comp Primrec.fst)
          (Equiv.Perm.primrec₂_compFinList.comp (Primrec.snd.comp Primrec.fst)
            Primrec.snd).to₂).to₂))
    Primrec.snd
    (primrec₂_addFresh.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private def subgroupClosureLists (M : ℕ) (gens : List (List ℕ)) : List (List ℕ) :=
  Nat.iterate (closureStep M gens) M.factorial [Equiv.Perm.idFinList M]

private lemma primrec₂_subgroupClosureLists : Primrec₂ subgroupClosureLists := by
  have hfact : Primrec Nat.factorial := by
    refine (Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun n ↦ ?_
    induction n with
    | zero => rfl
    | succ k ih =>
      change (k + 1) * Nat.rec 1 (fun n IH ↦ (k + 1, n, IH).2.1.succ * (k + 1, n, IH).2.2) k =
        (k + 1).factorial
      rw [Nat.factorial_succ, ← ih]; rfl
  exact (Primrec.nat_iterate (hfact.comp Primrec.fst)
    (Primrec.list_cons.comp (Equiv.Perm.primrec_idFinList.comp Primrec.fst) (Primrec.const []))
    primrec_closureStep.to₂).to₂

private lemma subgroupClosureLists_spec {M : ℕ} {gens : List (List ℕ)}
    (hgens : ∀ g ∈ gens, ∃ σ : Equiv.Perm (Fin M), Equiv.Perm.encodeFinList σ = g) :
    let H := Subgroup.closure {σ : Equiv.Perm (Fin M) | Equiv.Perm.encodeFinList σ ∈ gens}
    let L := subgroupClosureLists M gens
    L.head? = some (Equiv.Perm.idFinList M) ∧ L.Nodup ∧
      (∀ x ∈ L, ∃ σ ∈ H, Equiv.Perm.encodeFinList σ = x) ∧
      (∀ σ : Equiv.Perm (Fin M), Equiv.Perm.encodeFinList σ ∈ L ↔ σ ∈ H) := by
  intro H L
  let Lk : ℕ → List (List ℕ) := fun k ↦
    Nat.iterate (closureStep M gens) k [Equiv.Perm.idFinList M]
  have hinv : ∀ k : ℕ, (Lk k).head? = some (Equiv.Perm.idFinList M) ∧ (Lk k).Nodup ∧
      ∀ x ∈ Lk k, ∃ σ ∈ H, Equiv.Perm.encodeFinList σ = x := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨rfl, List.nodup_singleton _, fun x hx ↦ ?_⟩
      simp only [Lk, Function.iterate_zero, id_eq, List.mem_singleton] at hx
      exact ⟨1, H.one_mem, by simp [hx]⟩
    | succ k ih =>
      rcases ih with ⟨hh, hnd, hmem⟩
      dsimp only [Lk] at hh hnd hmem ⊢; rw [Function.iterate_succ_apply']; dsimp only [closureStep]
      refine ⟨head?_foldl_addFresh _ _ hh, nodup_foldl_addFresh _ _ hnd, fun x hx ↦ ?_⟩
      rw [mem_foldl_addFresh] at hx
      rcases hx with hx | hx
      · exact hmem x hx
      · simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx
        rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨a, ha, b, hb, rfl⟩
        · obtain ⟨σ, hσ⟩ := hgens x hx
          exact ⟨σ, Subgroup.subset_closure (by simpa [hσ] using hx), hσ⟩
        · obtain ⟨σ, hσ, rfl⟩ := hmem y hy; exact ⟨σ⁻¹, H.inv_mem hσ, by simp⟩
        · obtain ⟨σ₁, hσ₁, rfl⟩ := hmem a ha; obtain ⟨σ₂, hσ₂, rfl⟩ := hmem b hb
          exact ⟨σ₁ * σ₂, H.mul_mem hσ₁ hσ₂, by simp⟩
  have hlen_le : ∀ k : ℕ, (Lk k).length ≤ M.factorial := fun k ↦ by
    have ⟨_, hnd, hmem⟩ := hinv k
    have hcard : Fintype.card {x : List ℕ // x ∈ Lk k} ≤ Fintype.card (Equiv.Perm (Fin M)) :=
      Fintype.card_le_of_injective (fun x ↦ Classical.choose (hmem x.1 x.2)) fun x y hxy ↦
        Subtype.ext <| (Classical.choose_spec (hmem x.1 x.2)).2.symm.trans
          ((congrArg Equiv.Perm.encodeFinList hxy).trans (Classical.choose_spec (hmem y.1 y.2)).2)
    rw [Fintype.card_of_subtype _ (fun _ ↦ List.mem_toFinset), List.toFinset_card_of_nodup hnd,
      Fintype.card_perm, Fintype.card_fin] at hcard
    exact hcard
  have hsub : ∀ {k m : ℕ}, k ≤ m → ∀ {x}, x ∈ Lk k → x ∈ Lk m := by
    intro k m hkm x hx
    induction m with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hkm; exact hx
    | succ m ih =>
      rcases Nat.of_le_succ hkm with h | rfl
      · dsimp only [Lk]; rw [Function.iterate_succ_apply']
        exact (mem_foldl_addFresh _ _ _).mpr (Or.inl (ih h))
      · exact hx
  obtain ⟨hh, hnd, hmem⟩ := hinv M.factorial
  refine ⟨hh, hnd, hmem, fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩⟩
  · obtain ⟨τ, hτ, heq⟩ := hmem _ hσ; rwa [Equiv.Perm.encodeFinList_injective heq] at hτ
  · by_contra hnot
    have hgrow : ∀ k < M.factorial, (Lk k).length < (Lk (k + 1)).length := by
      intro k hk
      by_contra hle
      have hclosed : ∀ x ∈ (gens ++ (Lk k).map (Equiv.Perm.invFinList M) ++
          (Lk k).flatMap fun a ↦ (Lk k).map (Equiv.Perm.compFinList a)), x ∈ Lk k := by
        intro x hx; by_contra hx_nmem
        have hlt := length_lt_foldl_addFresh (hinv k).2.1 hx hx_nmem
        change (Lk k).length < (closureStep M gens (Lk k)).length at hlt
        rw [← Function.iterate_succ_apply' (closureStep M gens) k] at hlt
        exact hle hlt
      let H' : Subgroup (Equiv.Perm (Fin M)) :=
        { carrier := {τ | Equiv.Perm.encodeFinList τ ∈ Lk k}
          one_mem' := by
            simp only [Set.mem_ofPred_eq, Equiv.Perm.encodeFinList_one]
            have hhk := (hinv k).1
            cases hLk : Lk k with
            | nil => rw [hLk] at hhk; cases hhk
            | cons _ _ => rw [hLk] at hhk; cases hhk; exact List.mem_cons_self
          mul_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_ofPred_eq, ← Equiv.Perm.compFinList_encodeFinList]
            exact hclosed _ (List.mem_append_right _ (List.mem_flatMap.mpr
              ⟨_, ha, List.mem_map.mpr ⟨_, hb, rfl⟩⟩))
          inv_mem' := fun {a} ha ↦ by
            simp only [Set.mem_ofPred_eq, ← Equiv.Perm.invFinList_encodeFinList]
            exact hclosed _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨_, ha, rfl⟩))) }
      have hHle : H ≤ H' := by
        rw [Subgroup.closure_le]
        exact fun τ hτ ↦ hclosed _ (List.mem_append_left _ (List.mem_append_left _ hτ))
      exact hnot (hsub (Nat.le_of_lt hk) (hHle hσ))
    have hlow : ∀ k ≤ M.factorial, 1 + k ≤ (Lk k).length := fun k hk ↦ by
      induction k with
      | zero => simp [Lk]
      | succ k ih => have := hgrow k hk; have := ih (Nat.le_of_lt hk); omega
    have := hlow M.factorial le_rfl; have := hlen_le M.factorial; omega

private def qTable {n₀ : ℕ}
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))) (n : ℕ) : List (List ℕ) :=
  subgroupClosureLists (totalDegree (sepPairs F n))
    ((List.finRange n₀).map fun i ↦ blockGenList n₀ i (sepPairs F n))

private lemma computable_qTable {n₀ : ℕ}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))} (hF : Computable F) :
    Computable (qTable F) := by
  have hpairs := computable_sepPairs hF
  have hdeg : Computable fun n ↦ totalDegree (sepPairs F n) :=
    (primrec_totalDegree n₀).to_comp.comp hpairs
  have hgens : Computable fun n ↦ (List.finRange n₀).map fun i ↦ blockGenList n₀ i (sepPairs F n) :=
    (Primrec.list_map (Primrec.const (List.finRange n₀))
      ((primrec₂_blockGenList n₀).comp Primrec.snd Primrec.fst).to₂).to_comp.comp hpairs
  exact primrec₂_subgroupClosureLists.to_comp.comp hdeg hgens

/-- Computable cardinality $|Q_{n+1}|$ of the finite quotient at level `n`. -/
def qSize {n₀ : ℕ} (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))) (n : ℕ) : ℕ :=
  (qTable F n).length

theorem computable_qSize {n₀ : ℕ}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))} (hF : Computable F) :
    Computable (qSize F) :=
  Computable.list_length.comp (computable_qTable hF)

/-- Computable multiplication table on `Fin (qSize F n)` representing $Q_{n+1}$. -/
def qMul {n₀ : ℕ} (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (n x y : ℕ) : ℕ :=
  (qTable F n).idxOf (Equiv.Perm.compFinList ((qTable F n).getD x []) ((qTable F n).getD y []))

private lemma primrec₂_list_idxOf_listNat :
    Primrec₂ (fun (a : List ℕ) (l : List (List ℕ)) ↦ l.idxOf a) := by
  refine (Primrec.list_idxOf (α := List ℕ)).of_eq fun a l ↦ ?_
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.idxOf_cons, beq_iff_eq]
    split_ifs <;> simp [ih]

private lemma primrec₂_tableMul :
    Primrec₂ fun (T : List (List ℕ)) (p : ℕ × ℕ) ↦
      T.idxOf (Equiv.Perm.compFinList (T.getD p.1 []) (T.getD p.2 [])) :=
  (primrec₂_list_idxOf_listNat.comp
    (Equiv.Perm.primrec₂_compFinList.comp
      ((Primrec.list_getD ([] : List ℕ)).comp
        (Primrec.fst (α := List (List ℕ)) (β := ℕ × ℕ)) (Primrec.fst.comp Primrec.snd))
      ((Primrec.list_getD ([] : List ℕ)).comp
        (Primrec.fst (α := List (List ℕ)) (β := ℕ × ℕ)) (Primrec.snd.comp Primrec.snd)))
    (Primrec.fst (α := List (List ℕ)) (β := ℕ × ℕ))).to₂

theorem computable_qMul {n₀ : ℕ}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))} (hF : Computable F) :
    Computable (fun q : ℕ × ℕ × ℕ ↦ qMul F q.1 q.2.1 q.2.2) :=
  (primrec₂_tableMul.to_comp.comp ((computable_qTable hF).comp Computable.fst)
    Computable.snd).of_eq fun _ ↦ rfl

/-- Computable generator image index in `Fin (qSize F n)` of `φG (FreeGroup.of i)`. -/
def qGen {n₀ : ℕ} (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (n : ℕ) (i : Fin n₀) : ℕ :=
  (qTable F n).idxOf (blockGenList n₀ i (sepPairs F n))

theorem computable_qGen {n₀ : ℕ}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))} (hF : Computable F) :
    Computable (fun q : ℕ × Fin n₀ ↦ qGen F q.1 q.2) :=
  primrec₂_list_idxOf_listNat.to_comp.comp
    ((primrec₂_blockGenList n₀).to_comp.comp (Computable.snd (α := ℕ) (β := Fin n₀))
      ((computable_sepPairs hF).comp (Computable.fst (α := ℕ) (β := Fin n₀))))
    ((computable_qTable hF).comp (Computable.fst (α := ℕ) (β := Fin n₀)))

/-- Computable inverse table on `Fin (qSize F n)` representing $Q_{n+1}$. -/
def qInv {n₀ : ℕ} (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (n x : ℕ) : ℕ :=
  (qTable F n).idxOf (Equiv.Perm.invFinList (totalDegree (sepPairs F n)) ((qTable F n).getD x []))

private lemma primrec₂_tableInv :
    Primrec₂ fun (p : List (List ℕ) × ℕ) (x : ℕ) ↦
      p.1.idxOf (Equiv.Perm.invFinList p.2 (p.1.getD x [])) :=
  (primrec₂_list_idxOf_listNat.comp
    (Equiv.Perm.primrec₂_invFinList.comp
      (Primrec.snd.comp (Primrec.fst (α := List (List ℕ) × ℕ) (β := ℕ)))
      ((Primrec.list_getD ([] : List ℕ)).comp
        (Primrec.fst.comp (Primrec.fst (α := List (List ℕ) × ℕ) (β := ℕ)))
        Primrec.snd))
    (Primrec.fst.comp (Primrec.fst (α := List (List ℕ) × ℕ) (β := ℕ)))).to₂

theorem computable_qInv {n₀ : ℕ}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))} (hF : Computable F) :
    Computable (fun q : ℕ × ℕ ↦ qInv F q.1 q.2) :=
  (primrec₂_tableInv.to_comp.comp
    (((computable_qTable hF).comp (Computable.fst (α := ℕ) (β := ℕ))).pair
      ((primrec_totalDegree n₀).to_comp.comp
        ((computable_sepPairs hF).comp (Computable.fst (α := ℕ) (β := ℕ)))))
    Computable.snd).of_eq fun _ ↦ rfl

private lemma sepPairs_valid {G : Type*} [Group G] {n₀ : ℕ}
    {φG : FreeGroup (Fin n₀) →* G}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))}
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) (n : ℕ) :
    ∀ p ∈ sepPairs F n, ∀ i : Fin n₀, (Equiv.Perm.decodeFinList p.1 (p.2 i)).isSome := by
  intro p hp i
  obtain ⟨w, -, hw⟩ := List.mem_filterMap.mp hp
  obtain ⟨σ, hσ, -, -⟩ := Group.isPermSeparator_iff.mp (hF_sep w p hw)
  simp [hσ i]

private lemma ker_le_blockLiftHom {G : Type*} [Group G] {n₀ : ℕ}
    {φG : FreeGroup (Fin n₀) →* G}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))}
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) (n : ℕ) :
    φG.ker ≤ (blockLiftHom (sepPairs F n) (sepPairs_valid hF_sep n)).ker := by
  intro u hu; rw [MonoidHom.mem_ker, blockLiftHom_eq_one_iff]
  intro p hp_mem
  obtain ⟨w, -, hw⟩ := List.mem_filterMap.mp hp_mem
  obtain ⟨σ, hσ, hker_w, -⟩ := Group.isPermSeparator_iff.mp (hF_sep w p hw)
  have hσ_eq : (fun i ↦ (Equiv.Perm.decodeFinList p.1 (p.2 i)).getD 1) = σ := by
    funext i; simp [hσ i]
  exact hσ_eq ▸ MonoidHom.mem_ker.mp (hker_w hu)

private noncomputable def qEmbHom {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) (n : ℕ) :
    G →* Equiv.Perm (Fin (totalDegree (sepPairs F n))) :=
  (QuotientGroup.lift φG.ker (blockLiftHom (sepPairs F n) (sepPairs_valid hF_sep n))
    (ker_le_blockLiftHom hF_sep n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective φG hφG).symm.toMonoidHom

private lemma qEmbHom_comp_phiG {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) (n : ℕ)
    (u : FreeGroup (Fin n₀)) :
    qEmbHom φG hφG F hF_sep n (φG u) =
      blockLiftHom (sepPairs F n) (sepPairs_valid hF_sep n) u := by
  dsimp only [qEmbHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have heq : (QuotientGroup.quotientKerEquivOfSurjective φG hφG).symm (φG u) =
      QuotientGroup.mk u :=
    (QuotientGroup.quotientKerEquivOfSurjective φG hφG).injective
      (by rw [MulEquiv.apply_symm_apply]; rfl)
  rw [heq, QuotientGroup.lift_mk]

private lemma qEmbHom_range_eq {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) (n : ℕ) :
    (qEmbHom φG hφG F hF_sep n).range =
      Subgroup.closure {σ : Equiv.Perm (Fin (totalDegree (sepPairs F n))) |
        Equiv.Perm.encodeFinList σ ∈ (List.finRange n₀).map fun i ↦
          blockGenList n₀ i (sepPairs F n)} := by
  have hΨ_range : (qEmbHom φG hφG F hF_sep n).range =
      (blockLiftHom (sepPairs F n) (sepPairs_valid hF_sep n)).range := by
    ext σ; simp only [MonoidHom.mem_range]
    exact ⟨fun ⟨g, hg⟩ ↦ let ⟨u, hu⟩ := hφG g; ⟨u, by rw [← hu, qEmbHom_comp_phiG] at hg; exact hg⟩,
      fun ⟨u, hu⟩ ↦ ⟨φG u, by rw [qEmbHom_comp_phiG, hu]⟩⟩
  rw [hΨ_range]; apply le_antisymm
  · rintro σ ⟨u, rfl⟩
    induction u using FreeGroup.induction_on with
    | one => rw [map_one]; exact (Subgroup.closure _).one_mem
    | of i =>
      exact Subgroup.subset_closure (by
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_finRange, true_and]
        exact ⟨i, (encodeFinList_blockLiftHom_of _ _ i).symm⟩)
    | inv_of i =>
      rw [map_inv]; refine (Subgroup.closure _).inv_mem (Subgroup.subset_closure ?_)
      simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_finRange, true_and]
      exact ⟨i, (encodeFinList_blockLiftHom_of _ _ i).symm⟩
    | mul x y hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
  · rw [Subgroup.closure_le]; intro σ hσ
    simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_finRange, true_and] at hσ
    obtain ⟨i, hi⟩ := hσ
    exact ⟨FreeGroup.of i, Equiv.Perm.encodeFinList_injective
      (by rw [encodeFinList_blockLiftHom_of, hi])⟩

private lemma qTable_spec {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) (n : ℕ) :
    (qTable F n).head? = some (Equiv.Perm.idFinList (totalDegree (sepPairs F n))) ∧
      (qTable F n).Nodup ∧
      (∀ x ∈ qTable F n,
        ∃ σ ∈ (qEmbHom φG hφG F hF_sep n).range, Equiv.Perm.encodeFinList σ = x) ∧
      (∀ σ : Equiv.Perm (Fin (totalDegree (sepPairs F n))),
        Equiv.Perm.encodeFinList σ ∈ qTable F n ↔ σ ∈ (qEmbHom φG hφG F hF_sep n).range) := by
  have hgens : ∀ g ∈ (List.finRange n₀).map (fun i ↦ blockGenList n₀ i (sepPairs F n)),
      ∃ σ : Equiv.Perm (Fin (totalDegree (sepPairs F n))), Equiv.Perm.encodeFinList σ = g := by
    intro g hg; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact ⟨_, encodeFinList_blockLiftHom_of _ (sepPairs_valid hF_sep n) i⟩
  have hspec := subgroupClosureLists_spec hgens
  rwa [← qEmbHom_range_eq φG hφG F hF_sep n] at hspec

theorem qSize_pos {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) (n : ℕ) :
    0 < qSize F n := by
  have hhead := (qTable_spec φG hφG F hF_sep n).1
  cases hT : qTable F n with | nil => simp [hT] at hhead | cons _ _ => simp [qSize, hT]

section ChainQuotientAPI

variable {G : Type*} [Group G] {n₀ : ℕ}
  (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
  (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
  (hF_none : ∀ w, F w = none ↔ φG w = 1)
  (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p)

private lemma qEmbHom_ker_eq (n : ℕ) :
    (qEmbHom φG hφG F hF_sep n).ker = (computableChain φG hφG F hF_none hF_sep).N n := by
  ext g; obtain ⟨u, rfl⟩ := hφG g
  rw [MonoidHom.mem_ker, qEmbHom_comp_phiG, blockLiftHom_eq_one_iff, mem_computableChain_iff]
  exact ⟨fun h w hw p hp ↦ h p (List.mem_filterMap.mpr ⟨w, hw, hp⟩),
    fun h p hp ↦ let ⟨w, hw, hFw⟩ := List.mem_filterMap.mp hp; h w hw p hFw⟩

private noncomputable def qRangeEquiv (n : ℕ) :
    Q (computableChain φG hφG F hF_none hF_sep) n ≃* (qEmbHom φG hφG F hF_sep n).range :=
  (QuotientGroup.quotientMulEquivOfEq (qEmbHom_ker_eq φG hφG F hF_none hF_sep n).symm).trans
    (QuotientGroup.quotientKerEquivRange (qEmbHom φG hφG F hF_sep n))

/-- Canonical bijection `Q (computableChain ...) n ≃ Fin (qSize F n)` identifying cosets
with their positions in the computable finite subgroup table. -/
noncomputable def qEquiv (n : ℕ) :
    Q (computableChain φG hφG F hF_none hF_sep) n ≃ Fin (qSize F n) :=
  let hspec := qTable_spec φG hφG F hF_sep n
  let eTab : (qEmbHom φG hφG F hF_sep n).range ≃ Fin (qSize F n) :=
    { toFun := fun σ ↦ ⟨(qTable F n).idxOf (Equiv.Perm.encodeFinList σ.1),
        List.idxOf_lt_length_iff.mpr ((hspec.2.2.2 σ.1).mpr σ.2)⟩
      invFun := fun k ↦
        let hx := hspec.2.2.1 _ (List.getElem_mem (k.2 : k.1 < (qTable F n).length))
        ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext; apply Equiv.Perm.encodeFinList_injective
        have hidx : (qTable F n).idxOf (Equiv.Perm.encodeFinList σ.1) < (qTable F n).length :=
          List.idxOf_lt_length_iff.mpr ((hspec.2.2.2 σ.1).mpr σ.2)
        rw [(Classical.choose_spec (hspec.2.2.1 _ (List.getElem_mem hidx))).2]
        exact List.getElem_idxOf hidx
      right_inv := fun k ↦ by
        ext; dsimp only
        rw [(Classical.choose_spec (hspec.2.2.1 _ (List.getElem_mem (k.2 : k.1 < _)))).2]
        exact List.Nodup.idxOf_getElem hspec.2.1 k.1 k.2 }
  (qRangeEquiv φG hφG F hF_none hF_sep n).toEquiv.trans eTab

private lemma qEquiv_apply_val (n : ℕ) (q : Q (computableChain φG hφG F hF_none hF_sep) n) :
    (qEquiv φG hφG F hF_none hF_sep n q).1 =
      (qTable F n).idxOf (Equiv.Perm.encodeFinList
        (qRangeEquiv φG hφG F hF_none hF_sep n q).1) :=
  rfl

private lemma getElem_qTable_qEquiv (n : ℕ) (q : Q (computableChain φG hφG F hF_none hF_sep) n) :
    (qTable F n).getD (qEquiv φG hφG F hF_none hF_sep n q).1 [] =
      Equiv.Perm.encodeFinList (qRangeEquiv φG hφG F hF_none hF_sep n q).1 := by
  have hlt : (qEquiv φG hφG F hF_none hF_sep n q).1 < (qTable F n).length :=
    (qEquiv φG hφG F hF_none hF_sep n q).2
  rw [qEquiv_apply_val] at hlt ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_idxOf hlt

@[simp]
theorem qEquiv_one_val (n : ℕ) : (qEquiv φG hφG F hF_none hF_sep n 1).1 = 0 := by
  rw [qEquiv_apply_val, map_one]
  change (qTable F n).idxOf
    (Equiv.Perm.encodeFinList (1 : Equiv.Perm (Fin (totalDegree (sepPairs F n))))) = 0
  rw [Equiv.Perm.encodeFinList_one]
  have hhead := (qTable_spec φG hφG F hF_sep n).1
  cases hT : qTable F n with | nil => rw [hT] at hhead; cases hhead | cons _ _ =>
    rw [hT] at hhead; cases hhead; simp

@[simp]
theorem qEquiv_symm_zero (n : ℕ) :
    (qEquiv φG hφG F hF_none hF_sep n).symm ⟨0, qSize_pos φG hφG F hF_sep n⟩ = 1 :=
  (qEquiv φG hφG F hF_none hF_sep n).injective (Fin.ext (by simp))

theorem qEquiv_mul (n : ℕ) (q₁ q₂ : Q (computableChain φG hφG F hF_none hF_sep) n) :
    (qEquiv φG hφG F hF_none hF_sep n (q₁ * q₂)).1 =
      qMul F n (qEquiv φG hφG F hF_none hF_sep n q₁).1
        (qEquiv φG hφG F hF_none hF_sep n q₂).1 := by
  rw [qEquiv_apply_val, map_mul, Subgroup.coe_mul, ← Equiv.Perm.compFinList_encodeFinList,
    ← getElem_qTable_qEquiv φG hφG F hF_none hF_sep n q₁,
    ← getElem_qTable_qEquiv φG hφG F hF_none hF_sep n q₂]; rfl

theorem qEquiv_inv (n : ℕ) (q : Q (computableChain φG hφG F hF_none hF_sep) n) :
    (qEquiv φG hφG F hF_none hF_sep n q⁻¹).1 =
      qInv F n (qEquiv φG hφG F hF_none hF_sep n q).1 := by
  rw [qEquiv_apply_val, map_inv, Subgroup.coe_inv, ← Equiv.Perm.invFinList_encodeFinList,
    ← getElem_qTable_qEquiv φG hφG F hF_none hF_sep n q]; rfl

theorem qEquiv_gen (n : ℕ) (i : Fin n₀) :
    (qEquiv φG hφG F hF_none hF_sep n (φG (FreeGroup.of i) : Q _ n)).1 = qGen F n i := by
  rw [qEquiv_apply_val]; change (qTable F n).idxOf (Equiv.Perm.encodeFinList
    (qEmbHom φG hφG F hF_sep n (φG (FreeGroup.of i)))) = _
  rw [qEmbHom_comp_phiG, encodeFinList_blockLiftHom_of]; rfl

theorem qEquiv_gen_mul (n : ℕ) (i : Fin n₀)
    (q : Q (computableChain φG hφG F hF_none hF_sep) n) :
    (qEquiv φG hφG F hF_none hF_sep n ((φG (FreeGroup.of i) : Q _ n) * q)).1 =
      qMul F n (qGen F n i) (qEquiv φG hφG F hF_none hF_sep n q).1 := by
  rw [qEquiv_mul, qEquiv_gen]

end ChainQuotientAPI

theorem qMul_lt {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p)
    (n : ℕ) {x y : ℕ} (hx : x < qSize F n) (hy : y < qSize F n) :
    qMul F n x y < qSize F n := by
  let q₁ := (qEquiv φG hφG F hF_none hF_sep n).symm ⟨x, hx⟩
  let q₂ := (qEquiv φG hφG F hF_none hF_sep n).symm ⟨y, hy⟩
  rw [← show (qEquiv φG hφG F hF_none hF_sep n q₁).1 = x by simp [q₁],
      ← show (qEquiv φG hφG F hF_none hF_sep n q₂).1 = y by simp [q₂], ← qEquiv_mul]
  exact (qEquiv φG hφG F hF_none hF_sep n (q₁ * q₂)).2

theorem qGen_lt {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p)
    (n : ℕ) (i : Fin n₀) : qGen F n i < qSize F n :=
  qEquiv_gen φG hφG F hF_none hF_sep n i ▸ (qEquiv φG hφG F hF_none hF_sep n _).2

theorem qInv_lt {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p)
    (n : ℕ) {x : ℕ} (hx : x < qSize F n) : qInv F n x < qSize F n := by
  let q := (qEquiv φG hφG F hF_none hF_sep n).symm ⟨x, hx⟩
  rw [← show (qEquiv φG hφG F hF_none hF_sep n q).1 = x by simp [q], ← qEquiv_inv]
  exact (qEquiv φG hφG F hF_none hF_sep n q⁻¹).2

/-! ### 4. Computable Level-Action Permutation Tables and Main Theorems -/

private def listParity (l : List ℕ) : Bool :=
  (List.range l.length).foldl (fun b i ↦
    (List.range i).foldl (fun b' j ↦ xor b' (decide (l.getD i 0 < l.getD j 0))) b) false

private lemma primrec_listParity : Primrec listParity := by
  have hlt_rel : PrimrecRel fun (p : List ℕ × ℕ) (r : Bool × ℕ) ↦
      p.1.getD p.2 0 < p.1.getD r.2 0 :=
    Primrec.nat_lt.comp
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  have hlt : Primrec fun q : (List ℕ × ℕ) × (Bool × ℕ) ↦
      decide (q.1.1.getD q.1.2 0 < q.1.1.getD q.2.2 0) :=
    (Primrec.ite hlt_rel (Primrec.const true) (Primrec.const false)).of_eq fun q ↦ by
      split_ifs with h
      · exact (decide_eq_true h).symm
      · exact (decide_eq_false h).symm
  have hxor : Primrec₂ fun (a b : Bool) ↦ xor a b :=
    (Primrec.cond Primrec.fst (Primrec.cond Primrec.snd (Primrec.const false) (Primrec.const true))
      Primrec.snd).to₂.of_eq fun a b ↦ by cases a <;> cases b <;> rfl
  have hstep : Primrec₂ fun (a : List ℕ × (Bool × ℕ)) (r : Bool × ℕ) ↦
      xor r.1 (decide (a.1.getD a.2.2 0 < a.1.getD r.2 0)) :=
    (hxor.comp (Primrec.fst.comp Primrec.snd) hlt).comp
      (((Primrec.fst.comp Primrec.fst).pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd) |>.to₂
  have hinner : Primrec₂ fun (l : List ℕ) (p : Bool × ℕ) ↦
      (List.range p.2).foldl (fun b' j ↦ xor b' (decide (l.getD p.2 0 < l.getD j 0))) p.1 :=
    (Primrec.list_foldl (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd) hstep).to₂
  exact Primrec.list_foldl (Primrec.list_range.comp Primrec.list_length)
    (Primrec.const false) hinner

private lemma sgn_foldl {α : Type*} (f : α → Bool) (l : List α) (b : Bool) :
    (if l.foldl (fun acc x ↦ xor acc (f x)) b then (-1 : ℤˣ) else 1) =
      (if b then -1 else 1) * (l.map fun x ↦ if f x then (-1 : ℤˣ) else 1).prod := by
  induction l generalizing b with
  | nil => cases b <;> simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]
    cases b <;> cases f x <;> simp

private lemma prod_map_range {M : Type*} [CommMonoid M] (g : ℕ → M) (k : ℕ) :
    ((List.range k).map g).prod = ∏ i ∈ Finset.range k, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, Finset.prod_range_succ]

private lemma listParity_encodeFinList {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    listParity (Equiv.Perm.encodeFinList τ) = decide (Equiv.Perm.sign τ = -1) := by
  let l := Equiv.Perm.encodeFinList τ
  have hlen : l.length = m := Equiv.Perm.length_encodeFinList τ
  have houter : ∀ k : ℕ,
      (if (List.range k).foldl (fun b i ↦ (List.range i).foldl
          (fun b' j ↦ xor b' (decide (l.getD i 0 < l.getD j 0))) b) false
        then (-1 : ℤˣ) else 1) =
        ∏ i ∈ Finset.range k, ∏ j ∈ Finset.range i,
          (if l.getD i 0 < l.getD j 0 then (-1 : ℤˣ) else 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sgn_foldl,
        ih, prod_map_range, Finset.prod_range_succ]
      simp only [decide_eq_true_eq]
  have hsgn_eq : (if listParity l then (-1 : ℤˣ) else 1) = Equiv.Perm.sign τ := by
    have hpar : (if listParity l then (-1 : ℤˣ) else 1) =
        (if (List.range m).foldl (fun b i ↦ (List.range i).foldl
          (fun b' j ↦ xor b' (decide (l.getD i 0 < l.getD j 0))) b) false
        then (-1 : ℤˣ) else 1) := by simp [listParity, hlen]
    rw [hpar, houter m, Finset.prod_range, Equiv.Perm.sign_eq_prod_prod_Iio]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_range.mp hj).trans i.2⟩)
      (fun j hj ↦ Finset.mem_Iio.mpr (Finset.mem_range.mp hj))
      (fun _ _ _ _ h ↦ Fin.mk.inj h)
      (fun j hj ↦ ⟨j.1, Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hj)), rfl⟩)
      fun j hj ↦ ?_
    have hj_lt : j < i.1 := Finset.mem_range.mp hj
    have hget_i : l.getD i.1 0 = (τ i).1 := by
      have hi : i.1 < l.length := hlen.symm ▸ i.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        Equiv.Perm.getElem_encodeFinList]
    have hget_j : l.getD j 0 = (τ ⟨j, hj_lt.trans i.2⟩).1 := by
      have hj' : j < l.length := hlen.symm ▸ hj_lt.trans i.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
        Equiv.Perm.getElem_encodeFinList]
    have hne : τ ⟨j, hj_lt.trans i.2⟩ ≠ τ i := fun h ↦ hj_lt.ne (congrArg Fin.val (τ.injective h))
    rw [hget_i, hget_j]
    by_cases hlt : τ ⟨j, hj_lt.trans i.2⟩ < τ i
    · have h1 : ¬ (τ i).1 < (τ ⟨j, hj_lt.trans i.2⟩).1 := not_lt_of_gt hlt
      simp [hlt, h1]
    · have h1 : (τ i).1 < (τ ⟨j, hj_lt.trans i.2⟩).1 :=
        lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne.symm)
      simp [hlt, h1]
  cases hb : listParity l <;> simp [hb] at hsgn_eq <;> simp [← hsgn_eq]

private lemma phiAction_apply_pq {G : Type*} [Group G] (N : ResidualChain G) (n : ℕ) (g : G) :
    (Equiv.Perm.sign (lambdaAction N n g) = 1 →
      (phiAction N n g : Equiv.Perm (Alphabet N n)) (Sum.inr .p) = Sum.inr .p ∧
      (phiAction N n g : Equiv.Perm (Alphabet N n)) (Sum.inr .q) = Sum.inr .q) ∧
    (Equiv.Perm.sign (lambdaAction N n g) = -1 →
      (phiAction N n g : Equiv.Perm (Alphabet N n)) (Sum.inr .p) = Sum.inr .q ∧
      (phiAction N n g : Equiv.Perm (Alphabet N n)) (Sum.inr .q) = Sum.inr .p) := by
  let τ : Equiv.Perm (Alphabet N n) := phiAction N n g
  have hin_pq : ∀ e : Extra5, e = .p ∨ e = .q →
      τ (Sum.inr e) = Sum.inr .p ∨ τ (Sum.inr e) = Sum.inr .q := by
    intro e he
    cases h : τ (Sum.inr e) with
    | inl q =>
      have hpre := phiAction_apply_inl N n g ((g⁻¹ : Q N n) * q)
      have h1 : (g : Q N n) * ((g⁻¹ : Q N n) * q) = q := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      rw [h1] at hpre
      exact (Sum.inl_ne_inr (τ.injective (hpre.trans h.symm))).elim
    | inr e' =>
      cases e' with
      | x =>
        have hinj := τ.injective (h.trans (phiAction_apply_x N n g).symm)
        rcases he with rfl | rfl <;> cases hinj
      | y =>
        have hinj := τ.injective (h.trans (phiAction_apply_y N n g).symm)
        rcases he with rfl | rfl <;> cases hinj
      | z =>
        have hinj := τ.injective (h.trans (phiAction_apply_z N n g).symm)
        rcases he with rfl | rfl <;> cases hinj
      | p => exact Or.inl rfl
      | q => exact Or.inr rfl
  have hτ_sgn : Equiv.Perm.sign τ = 1 := Equiv.Perm.mem_alternatingGroup.mp (phiAction N n g).2
  rcases hin_pq .p (Or.inl rfl) with hp | hp
  · have hq : τ (Sum.inr .q) = Sum.inr .q :=
      (hin_pq .q (Or.inr rfl)).resolve_left fun h ↦ by cases τ.injective (h.trans hp.symm)
    have heq : τ = Equiv.Perm.sumCongr (lambdaAction N n g) 1 := by
      ext a
      cases a with
      | inl q => dsimp [τ]; rw [phiAction_apply_inl]; simp
      | inr e =>
        cases e <;> simp [τ, hp, hq, phiAction_apply_x, phiAction_apply_y, phiAction_apply_z]
    have hsgn : Equiv.Perm.sign (lambdaAction N n g) = 1 := by
      simpa [hτ_sgn, Equiv.Perm.sign_sumCongr] using (congrArg Equiv.Perm.sign heq).symm
    exact ⟨fun _ ↦ ⟨hp, hq⟩, fun h1 ↦ by simp [hsgn] at h1⟩
  · have hq : τ (Sum.inr .q) = Sum.inr .p :=
      (hin_pq .q (Or.inr rfl)).resolve_right fun h ↦ by cases τ.injective (h.trans hp.symm)
    have heq : τ = Equiv.Perm.sumCongr (lambdaAction N n g) (Equiv.swap .p .q) := by
      ext a
      cases a with
      | inl q => dsimp [τ]; rw [phiAction_apply_inl]; simp
      | inr e =>
        cases e with
        | x => simp [τ, phiAction_apply_x, Equiv.swap_apply_of_ne_of_ne]
        | y => simp [τ, phiAction_apply_y, Equiv.swap_apply_of_ne_of_ne]
        | z => simp [τ, phiAction_apply_z, Equiv.swap_apply_of_ne_of_ne]
        | p => simp [τ, hp]
        | q => simp [τ, hq]
    have hsgn : Equiv.Perm.sign (lambdaAction N n g) = -1 := by
      have hne : (Extra5.p : Extra5) ≠ .q := by decide
      have hs := congrArg Equiv.Perm.sign heq
      rw [hτ_sgn, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_swap hne] at hs
      rcases Int.units_eq_one_or (Equiv.Perm.sign (lambdaAction N n g)) with h | h
      · rw [h] at hs; simp at hs
      · exact h
    exact ⟨fun h1 ↦ by simp [hsgn] at h1, fun _ ↦ ⟨hp, hq⟩⟩

private def extra5ToFin5 : Extra5 ≃ Fin 5 where
  toFun | .x => 0 | .y => 1 | .z => 2 | .p => 3 | .q => 4
  invFun | ⟨0, _⟩ => .x | ⟨1, _⟩ => .y | ⟨2, _⟩ => .z | ⟨3, _⟩ => .p | ⟨4, _⟩ => .q
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical level-`n` bijection `Alphabet (computableChain ...) n ≃ Fin (qSize F n + 5)`. -/
noncomputable def alphaEquiv {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) (n : ℕ) :
    Alphabet (computableChain φG hφG F hF_none hF_sep) n ≃ Fin (qSize F n + 5) :=
  (Equiv.sumCongr (qEquiv φG hφG F hF_none hF_sep n) extra5ToFin5).trans finSumFinEquiv

@[simp]
theorem alphaEquiv_inl_val {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) (n : ℕ)
    (q : Q (computableChain φG hφG F hF_none hF_sep) n) :
    (alphaEquiv φG hφG F hF_none hF_sep n (Sum.inl q)).1 =
      (qEquiv φG hφG F hF_none hF_sep n q).1 := by
  simp [alphaEquiv]

@[simp]
theorem alphaEquiv_inr_val {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) (n : ℕ) (e : Extra5) :
    (alphaEquiv φG hφG F hF_none hF_sep n (Sum.inr e)).1 =
      qSize F n + match e with | .x => 0 | .y => 1 | .z => 2 | .p => 3 | .q => 4 := by
  cases e <;> simp [alphaEquiv, extra5ToFin5]

/-- Computable permutation table for `phiAction (computableChain ...) n (φG (FreeGroup.of i))`
acting on `Fin (qSize F n + 5)`. -/
def phiPermList {n₀ : ℕ}
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (n : ℕ) (i : Fin n₀) : List ℕ :=
  let m := qSize F n
  let lam := (List.range m).map fun j ↦ qMul F n (qGen F n i) j
  let tail := if listParity lam
    then [m, m + 1, m + 2, m + 4, m + 3]
    else [m, m + 1, m + 2, m + 3, m + 4]
  lam ++ tail

private lemma primrec_phiTail :
    Primrec₂ fun (m : ℕ) (b : Bool) ↦
      if b then [m, m + 1, m + 2, m + 4, m + 3] else [m, m + 1, m + 2, m + 3, m + 4] := by
  have mkList : ∀ a b c d e : ℕ,
      Primrec (fun m : ℕ ↦ [m + a, m + b, m + c, m + d, m + e]) := fun a b c d e ↦
    Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.id (Primrec.const a))
      (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.id (Primrec.const b))
        (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.id (Primrec.const c))
          (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.id (Primrec.const d))
            (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.id (Primrec.const e))
              (Primrec.const [])))))
  exact (Primrec.cond Primrec.snd ((mkList 0 1 2 4 3).comp Primrec.fst)
    ((mkList 0 1 2 3 4).comp Primrec.fst)).to₂.of_eq fun _ _ ↦ by simp [Bool.cond_eq_ite]

theorem computable_phiPermList {n₀ : ℕ}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))} (hF : Computable F) :
    Computable (fun p : ℕ × Fin n₀ ↦ phiPermList F p.1 p.2) := by
  have hm := (computable_qSize hF).comp (Computable.fst (α := ℕ) (β := Fin n₀))
  have hmul : Computable₂ fun (p : ℕ × Fin n₀) (j : ℕ) ↦ qMul F p.1 (qGen F p.1 p.2) j :=
    ((computable_qMul hF).comp ((Computable.fst.comp Computable.fst).pair
      ((computable_qGen hF).comp Computable.fst |>.pair Computable.snd))).to₂
  have hlam := computable_list_map (Primrec.list_range.to_comp.comp hm) hmul
  exact (Computable.list_append.comp hlam
    (primrec_phiTail.to_comp.comp hm (primrec_listParity.to_comp.comp hlam))).of_eq fun _ ↦ rfl

theorem decodeFinList_phiPermList {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p)
    (n : ℕ) (i : Fin n₀) :
    Equiv.Perm.decodeFinList (qSize F n + 5) (phiPermList F n i) =
      some ((alphaEquiv φG hφG F hF_none hF_sep n).permCongr
        (phiAction (computableChain φG hφG F hF_none hF_sep) n (φG (FreeGroup.of i)) :
          Equiv.Perm (Alphabet (computableChain φG hφG F hF_none hF_sep) n))) := by
  rw [Equiv.Perm.decodeFinList_eq_some_iff]
  let N := computableChain φG hφG F hF_none hF_sep
  let qE := qEquiv φG hφG F hF_none hF_sep n
  let aE := alphaEquiv φG hφG F hF_none hF_sep n
  let lamPerm : Equiv.Perm (Fin (qSize F n)) :=
    qE.permCongr (lambdaAction N n (φG (FreeGroup.of i)))
  have hlam_enc : Equiv.Perm.encodeFinList lamPerm =
      (List.range (qSize F n)).map fun j ↦ qMul F n (qGen F n i) j := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [Equiv.Perm.getElem_encodeFinList, List.getElem_map, List.getElem_range]
    dsimp only [lamPerm, Equiv.permCongr_apply]
    rw [lambdaAction_apply, qEquiv_gen_mul, Equiv.apply_symm_apply]
  have hsgn : listParity ((List.range (qSize F n)).map fun j ↦ qMul F n (qGen F n i) j) =
      decide (Equiv.Perm.sign (lambdaAction N n (φG (FreeGroup.of i))) = -1) := by
    rw [← hlam_enc, listParity_encodeFinList, Equiv.Perm.sign_permCongr]
  refine List.ext_getElem (by simp [phiPermList]; split_ifs <;> simp) fun k hk hkl ↦ ?_
  have hkm : k < qSize F n + 5 := by simpa using hk
  rw [Equiv.Perm.getElem_encodeFinList]; dsimp only [Equiv.permCongr_apply]
  by_cases hk_q : k < qSize F n
  · have hcast : (⟨k, hkm⟩ : Fin (qSize F n + 5)) = Fin.castAdd 5 ⟨k, hk_q⟩ := rfl
    have ha_symm : aE.symm ⟨k, hkm⟩ = Sum.inl (qE.symm ⟨k, hk_q⟩) := by
      dsimp only [aE, alphaEquiv]
      rw [hcast, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_castAdd]; rfl
    dsimp only [phiPermList] at hkl ⊢
    rw [List.getElem_append_left (by simp [hk_q]), List.getElem_map, List.getElem_range, ha_symm,
      phiAction_apply_inl]
    change (aE (Sum.inl ((φG (FreeGroup.of i) : Q N n) * qE.symm ⟨k, hk_q⟩))).1 = _
    rw [alphaEquiv_inl_val, qEquiv_gen_mul, Equiv.apply_symm_apply]
  · have hk_ge : qSize F n ≤ k := Nat.le_of_not_lt hk_q
    have hr : k - qSize F n < 5 := by omega
    have hget : (phiPermList F n i)[k]'hkl =
        (if listParity ((List.range (qSize F n)).map fun j ↦ qMul F n (qGen F n i) j)
          then [qSize F n, qSize F n + 1, qSize F n + 2, qSize F n + 4, qSize F n + 3]
          else [qSize F n, qSize F n + 1, qSize F n + 2, qSize F n + 3,
            qSize F n + 4])[k - qSize F n]'(by split_ifs <;> simp [hr]) := by
      dsimp only [phiPermList] at hkl ⊢
      rw [List.getElem_append_right (by simp [hk_ge])]
      simp only [List.length_map, List.length_range]
    have hcast : (⟨k, hkm⟩ : Fin (qSize F n + 5)) = Fin.natAdd (qSize F n) ⟨k - qSize F n, hr⟩ :=
      Fin.ext (by simp [Nat.add_sub_cancel' hk_ge])
    have ha_symm : aE.symm ⟨k, hkm⟩ = Sum.inr (extra5ToFin5.symm ⟨k - qSize F n, hr⟩) := by
      dsimp only [aE, alphaEquiv]
      rw [hcast, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_natAdd]; rfl
    rw [hget, hsgn, ha_symm]
    obtain ⟨r, hr_eq⟩ : ∃ r : Fin 5, r.1 = k - qSize F n := ⟨⟨k - qSize F n, hr⟩, rfl⟩
    simp_rw [← hr_eq]
    have hpq := phiAction_apply_pq (computableChain φG hφG F hF_none hF_sep) n (φG (FreeGroup.of i))
    rcases Int.units_eq_one_or (Equiv.Perm.sign (lambdaAction N n (φG (FreeGroup.of i)))) with
      hs1 | hs1
    · fin_cases r <;> dsimp [extra5ToFin5]
      · simp [hs1, phiAction_apply_x]
      · simp [hs1, phiAction_apply_y]
      · simp [hs1, phiAction_apply_z]
      · rw [(hpq.1 hs1).1, alphaEquiv_inr_val]; simp [hs1]
      · rw [(hpq.1 hs1).2, alphaEquiv_inr_val]; simp [hs1]
    · fin_cases r <;> dsimp [extra5ToFin5]
      · simp [hs1, phiAction_apply_x]
      · simp [hs1, phiAction_apply_y]
      · simp [hs1, phiAction_apply_z]
      · rw [(hpq.2 hs1).1, alphaEquiv_inr_val]; simp [hs1]
      · rw [(hpq.2 hs1).2, alphaEquiv_inr_val]; simp [hs1]

/-- `Primcodable` instance on `Letter6` via `letter6EquivFin6`. -/
instance instPrimcodableLetter6 : Primcodable Letter6 :=
  Primcodable.ofEquiv (Fin 6) letter6EquivFin6

/-- Canonical finitization equivalence for `AltLetter6`. -/
noncomputable def altLetter6EquivFin : AltLetter6 ≃ Fin (Fintype.card AltLetter6) := by
  classical exact Fintype.equivFin AltLetter6

/-- `Primcodable` instance on `AltLetter6` via `altLetter6EquivFin`. -/
noncomputable instance instPrimcodableAltLetter6 : Primcodable AltLetter6 :=
  Primcodable.ofEquiv (Fin (Fintype.card AltLetter6)) altLetter6EquivFin

private def letter6Pos (m : ℕ) : Letter6 → ℕ
  | .x => m | .y => m + 1 | .z => m + 2 | .o => 0 | .p => m + 3 | .q => m + 4

private lemma letter6Pos_eq_alphaEquiv {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p)
    (n : ℕ) (l : Letter6) :
    (alphaEquiv φG hφG F hF_none hF_sep n
      (letter6ToAlphabet (computableChain φG hφG F hF_none hF_sep) n l)).1 =
      letter6Pos (qSize F n) l := by
  cases l <;> simp [alphaEquiv, letter6Pos, extra5ToFin5]

/-- Computable permutation table for `psiAction (computableChain ...) n σ` acting on
`Fin (qSize F n + 5)`. -/
def psiPermList {n₀ : ℕ}
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (n : ℕ) (σ : AltLetter6) : List ℕ :=
  let m := qSize F n
  letter6Pos m (σ.1 .o) :: ((List.range (m - 1)).map (· + 1) ++
    [letter6Pos m (σ.1 .x), letter6Pos m (σ.1 .y), letter6Pos m (σ.1 .z),
     letter6Pos m (σ.1 .p), letter6Pos m (σ.1 .q)])

private lemma primrec_letter6Pos : Primrec₂ letter6Pos := by
  have heq : ∀ l₀ : Letter6, PrimrecPred fun p : ℕ × Letter6 ↦ p.2 = l₀ := fun l₀ ↦
    Primrec.eq.comp Primrec.snd (Primrec.const l₀)
  refine (Primrec.ite (heq .x) Primrec.fst
    (Primrec.ite (heq .y) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
      (Primrec.ite (heq .z) (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
        (Primrec.ite (heq .o) (Primrec.const 0)
          (Primrec.ite (heq .p) (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))
            (Primrec.nat_add.comp Primrec.fst (Primrec.const 4))))))).to₂.of_eq
    fun m l ↦ by cases l <;> simp [letter6Pos]

private lemma primrec_altLetter6_eval (l : Letter6) :
    Primrec fun σ : AltLetter6 ↦ σ.1 l := by
  let tab : List Letter6 := List.ofFn fun i : Fin (Fintype.card AltLetter6) ↦
    (altLetter6EquivFin.symm i).1 l
  have htab : Primrec fun i : Fin (Fintype.card AltLetter6) ↦ tab.getD i.1 l :=
    (Primrec.list_getD l).comp (Primrec.const tab) Primrec.fin_val
  refine (htab.comp (Primrec.of_equiv (e := altLetter6EquivFin))).of_eq fun σ ↦ ?_
  have hlt : (altLetter6EquivFin σ).1 < tab.length := by simp [tab]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_ofFn, Equiv.symm_apply_apply]

theorem computable_psiPermList {n₀ : ℕ}
    {F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ))} (hF : Computable F) :
    Computable (fun p : ℕ × AltLetter6 ↦ psiPermList F p.1 p.2) := by
  have hm := (computable_qSize hF).comp (Computable.fst (α := ℕ) (β := AltLetter6))
  have hm1 := (Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)).to₂).to_comp.comp hm
  have hpos : ∀ l : Letter6,
      Computable fun p : ℕ × AltLetter6 ↦ letter6Pos (qSize F p.1) (p.2.1 l) := fun l ↦
    primrec_letter6Pos.to_comp.comp hm ((primrec_altLetter6_eval l).to_comp.comp Computable.snd)
  have htail := Computable.list_cons.comp (hpos .x) (Computable.list_cons.comp (hpos .y)
    (Computable.list_cons.comp (hpos .z) (Computable.list_cons.comp (hpos .p)
      (Computable.list_cons.comp (hpos .q) (Computable.const [])))))
  exact (Computable.list_cons.comp (hpos .o) (Computable.list_append.comp hm1 htail)).of_eq
    fun _ ↦ rfl

theorem decodeFinList_psiPermList {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p)
    (n : ℕ) (σ : AltLetter6) :
    Equiv.Perm.decodeFinList (qSize F n + 5) (psiPermList F n σ) =
      some ((alphaEquiv φG hφG F hF_none hF_sep n).permCongr
        (psiAction (computableChain φG hφG F hF_none hF_sep) n σ :
          Equiv.Perm (Alphabet (computableChain φG hφG F hF_none hF_sep) n))) := by
  rw [Equiv.Perm.decodeFinList_eq_some_iff]
  let N := computableChain φG hφG F hF_none hF_sep
  let qE := qEquiv φG hφG F hF_none hF_sep n
  let aE := alphaEquiv φG hφG F hF_none hF_sep n
  have hm_pos : 0 < qSize F n := qSize_pos φG hφG F hF_sep n
  refine List.ext_getElem (by simp [psiPermList]; omega) fun k hk _ ↦ ?_
  have hkm : k < qSize F n + 5 := by simpa using hk
  rw [Equiv.Perm.getElem_encodeFinList]; dsimp only [Equiv.permCongr_apply]
  by_cases hk0 : k = 0
  · subst hk0
    have ha0 : aE.symm ⟨0, hkm⟩ = letter6ToAlphabet N n .o := by
      have hcast : (⟨0, hkm⟩ : Fin (qSize F n + 5)) = Fin.castAdd 5 ⟨0, hm_pos⟩ := rfl
      dsimp only [aE, alphaEquiv]
      rw [hcast, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_castAdd]
      simp [qEquiv_symm_zero, letter6ToAlphabet_o]
    rw [ha0, psiAction_apply_letter6, letter6Pos_eq_alphaEquiv]; rfl
  · by_cases hk_q : k < qSize F n
    · have hk_sub : k - 1 < qSize F n - 1 := by omega
      have hmid : (psiPermList F n σ)[k] = k := by
        have hget1 : (psiPermList F n σ)[k] =
            (((List.range (qSize F n - 1)).map (· + 1)) ++
              [letter6Pos (qSize F n) (σ.1 .x), letter6Pos (qSize F n) (σ.1 .y),
               letter6Pos (qSize F n) (σ.1 .z), letter6Pos (qSize F n) (σ.1 .p),
               letter6Pos (qSize F n) (σ.1 .q)])[k - 1]'(by simp; omega) := by
          cases k with | zero => exact (hk0 rfl).elim | succ _ => rfl
        rw [hget1, List.getElem_append_left (by simp [hk_sub]), List.getElem_map,
          List.getElem_range]; omega
      have hcast : (⟨k, hkm⟩ : Fin (qSize F n + 5)) = Fin.castAdd 5 ⟨k, hk_q⟩ := rfl
      have ha_q : aE.symm ⟨k, hkm⟩ = Sum.inl (qE.symm ⟨k, hk_q⟩) := by
        dsimp only [aE, alphaEquiv]
        rw [hcast, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_castAdd]; rfl
      have hnotmem : Sum.inl (qE.symm ⟨k, hk_q⟩) ∉ letter6Finset N n := by
        rw [mem_letter6Finset_iff]; rintro ⟨l, hl⟩
        cases l <;> simp only [letter6ToAlphabet_x, letter6ToAlphabet_y, letter6ToAlphabet_z,
          letter6ToAlphabet_o, letter6ToAlphabet_p, letter6ToAlphabet_q] at hl
        · cases hl
        · cases hl
        · cases hl
        · have h1 := congrArg (fun x ↦ (qE x).1) (Sum.inl.inj hl)
          simp only [qE, qEquiv_one_val, Equiv.apply_symm_apply] at h1; exact hk0 h1.symm
        · cases hl
        · cases hl
      rw [hmid, ha_q, psiAction_apply_of_notMem N n σ hnotmem]
      exact congrArg Fin.val (ha_q ▸ aE.apply_symm_apply ⟨k, hkm⟩)
    · have hk_ge : qSize F n ≤ k := Nat.le_of_not_lt hk_q
      have hr : k - qSize F n < 5 := by omega
      have hget : (psiPermList F n σ)[k] =
          [letter6Pos (qSize F n) (σ.1 .x), letter6Pos (qSize F n) (σ.1 .y),
           letter6Pos (qSize F n) (σ.1 .z), letter6Pos (qSize F n) (σ.1 .p),
           letter6Pos (qSize F n) (σ.1 .q)][k - qSize F n]'(by simp [hr]) := by
        cases k with | zero => omega | succ k' =>
          change (((List.range (qSize F n - 1)).map (· + 1)) ++ _)[k']'(_) = _
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range]; congr 1; omega
      have hcast : (⟨k, hkm⟩ : Fin (qSize F n + 5)) = Fin.natAdd (qSize F n) ⟨k - qSize F n, hr⟩ :=
        Fin.ext (by simp [Nat.add_sub_cancel' hk_ge])
      have ha_symm : aE.symm ⟨k, hkm⟩ = Sum.inr (extra5ToFin5.symm ⟨k - qSize F n, hr⟩) := by
        dsimp only [aE, alphaEquiv]
        rw [hcast, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_natAdd]; rfl
      rw [hget, ha_symm]
      obtain ⟨r, hr_eq⟩ : ∃ r : Fin 5, r.1 = k - qSize F n := ⟨⟨k - qSize F n, hr⟩, rfl⟩
      simp_rw [← hr_eq]
      fin_cases r <;> dsimp [extra5ToFin5]
      · rw [← letter6ToAlphabet_x N n, psiAction_apply_letter6, letter6Pos_eq_alphaEquiv]
      · rw [← letter6ToAlphabet_y N n, psiAction_apply_letter6, letter6Pos_eq_alphaEquiv]
      · rw [← letter6ToAlphabet_z N n, psiAction_apply_letter6, letter6Pos_eq_alphaEquiv]
      · rw [← letter6ToAlphabet_p N n, psiAction_apply_letter6, letter6Pos_eq_alphaEquiv]
      · rw [← letter6ToAlphabet_q N n, psiAction_apply_letter6, letter6Pos_eq_alphaEquiv]

/-- **Computable quotient epimorphisms:** if `G` is
$\mathrm{EFRF}^+$ and recursively presented, then for any finite generating surjection
`φG : FreeGroup (Fin n₀) →* G`, there exists a residual chain `N` together with computable quotient
tables `(size, mul, gen)` matching `Q N n` via bijections `e n : Q N n ≃ Fin (size n)` such that
every nontrivial element of `N.N n` has word length `> n + 1`. -/
theorem computable_quotientHom_of_isEFRFPlus {G : Type*} [Group G]
    (hE : Group.IsEFRFPlus G) (hR : Group.IsRecursivelyPresented G) {n₀ : ℕ}
    {φG : FreeGroup (Fin n₀) →* G} (hφG : Function.Surjective φG) :
    ∃ (N : ResidualChain G) (size : ℕ → ℕ) (mul : ℕ → ℕ → ℕ → ℕ) (gen : ℕ → Fin n₀ → ℕ)
      (e : ∀ n, Q N n ≃ Fin (size n)),
      Computable size ∧ Computable (fun p : ℕ × ℕ × ℕ ↦ mul p.1 p.2.1 p.2.2) ∧
      Computable (fun p : ℕ × Fin n₀ ↦ gen p.1 p.2) ∧ (∀ n, 0 < size n) ∧
      (∀ n, (e n 1).1 = 0) ∧ (∀ n q₁ q₂, (e n (q₁ * q₂)).1 = mul n (e n q₁).1 (e n q₂).1) ∧
      (∀ n i, (e n (φG (FreeGroup.of i) : Q N n)).1 = gen n i) ∧
      (∀ n (w : FreeGroup (Fin n₀)), w.toWord.length ≤ n + 1 → φG w ∈ N.N n → φG w = 1) := by
  obtain ⟨F, hF_comp, hF_none, hF_sep⟩ := computable_separation_of_isEFRFPlus hE hR hφG
  exact ⟨computableChain φG hφG F hF_none hF_sep, qSize F, qMul F, qGen F,
    qEquiv φG hφG F hF_none hF_sep, computable_qSize hF_comp, computable_qMul hF_comp,
    computable_qGen hF_comp, qSize_pos φG hφG F hF_sep, qEquiv_one_val φG hφG F hF_none hF_sep,
    qEquiv_mul φG hφG F hF_none hF_sep, qEquiv_gen φG hφG F hF_none hF_sep,
    fun n w hlen hmem ↦ wordLength_gt_of_mem_computableChain φG hφG F hF_none hF_sep hlen hmem⟩

/-- **Computable chain with level actions:**
for any recursively presented $\mathrm{EFRF}^+$ group `G` generated by `φG`, there exists a
residual chain `N` with computable quotient size `size`, levelwise alphabet bijections
`α n : Alphabet N n ≃ Fin (size n + 5)`, and computable permutation-list tables for
`phiAction N n (φG (FreeGroup.of i))` and `psiAction N n σ` satisfying the word-length lower bound
on `N.N n`. -/
theorem exists_computable_chain_with_Y {G : Type*} [Group G]
    (hE : Group.IsEFRFPlus G) (hR : Group.IsRecursivelyPresented G) {n₀ : ℕ}
    {φG : FreeGroup (Fin n₀) →* G} (hφG : Function.Surjective φG) :
    ∃ (N : ResidualChain G) (size : ℕ → ℕ) (phiL : ℕ → Fin n₀ → List ℕ)
      (psiL : ℕ → AltLetter6 → List ℕ) (α : ∀ n, Alphabet N n ≃ Fin (size n + 5)),
      Computable size ∧ Computable (fun p : ℕ × Fin n₀ ↦ phiL p.1 p.2) ∧
      Computable (fun p : ℕ × AltLetter6 ↦ psiL p.1 p.2) ∧ (∀ n, 0 < size n) ∧
      (∀ n (w : FreeGroup (Fin n₀)), w.toWord.length ≤ n + 1 → φG w ∈ N.N n → φG w = 1) ∧
      (∀ n i, Equiv.Perm.decodeFinList (size n + 5) (phiL n i) =
        some ((α n).permCongr (phiAction N n (φG (FreeGroup.of i)) :
          Equiv.Perm (Alphabet N n)))) ∧
      (∀ n σ, Equiv.Perm.decodeFinList (size n + 5) (psiL n σ) =
        some ((α n).permCongr (psiAction N n σ : Equiv.Perm (Alphabet N n)))) ∧
      (∀ n (e : Extra5), (α n (Sum.inr e)).1 =
        size n + match e with | .x => 0 | .y => 1 | .z => 2 | .p => 3 | .q => 4) := by
  obtain ⟨F, hF_comp, hF_none, hF_sep⟩ := computable_separation_of_isEFRFPlus hE hR hφG
  exact ⟨computableChain φG hφG F hF_none hF_sep, qSize F, phiPermList F, psiPermList F,
    alphaEquiv φG hφG F hF_none hF_sep, computable_qSize hF_comp, computable_phiPermList hF_comp,
    computable_psiPermList hF_comp, qSize_pos φG hφG F hF_sep,
    fun n w hlen hmem ↦ wordLength_gt_of_mem_computableChain φG hφG F hF_none hF_sep hlen hmem,
    decodeFinList_phiPermList φG hφG F hF_none hF_sep,
    decodeFinList_psiPermList φG hφG F hF_none hF_sep,
    alphaEquiv_inr_val φG hφG F hF_none hF_sep⟩

end

end Papers.arxiv_2509_12161
