module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, "Permutation
   patterns in streams", arXiv:2507.11291, https://arxiv.org/abs/2507.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11291.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Preliminaries: Communication Complexity and Symmetries

This module formalizes Sections 2.2 and 2.3 of Benjamin Aram Berendsohn,
*Permutation patterns in streams* (`arXiv:2507.11291`).

## Main results

* `ecomplexityFun_disjFun`, `ecomplexityFun_intersectsFun`: direct 1:1 recall of the
  Kushilevitz–Nisan deterministic communication complexity bound $\mathrm{DCC}(\mathrm{Disj}_n)
  = n + 1$ (`Cslib.Communication.ecomplexity_disjointness`).
* `ecomplexityFun_le_of_isKHard`, `ecomplexityFun_le_of_solvableInSpace_of_isKHard`: Lemma
  `p:cc-lb` (`main.tex:303`), converting $k$-$Q$-hardness into a $p$-pass streaming space lower
  bound $\mathrm{DCC}(Q) / (2kp)$.
* `minPassSpace_complement_ppm`, `minPassSpace_complement_seqPpm`: Lemma `p:complement`
  (`main.tex:318`), equality of space complexity under pattern complement.
* `isKHard_reverse_ppm_transpose`, `isKHard_reverse_ppm_of_symm`, and the counterexample
  `exists_asymmetric_not_isKHard_reverse_ppm`: Observation `p:cc-hard-reverse` (`main.tex:329`),
  showing reversal transposes Alice and Bob (hence preserves $k$-$Q$-hardness for symmetric $Q$
  such as disjointness/intersection, while failing for asymmetric $Q$ at $n = 7, \pi = 4123$).
-/

public section

namespace Papers.arxiv_2507_11291

open Cslib Cslib.Streaming Cslib.Communication

/-! ### Section 2.2: Disjointness communication complexity (Kushilevitz–Nisan) -/

/-- Kushilevitz–Nisan (`main.tex:289`): the deterministic communication complexity of
$\mathrm{Disj}_n$ is $n + 1$ for every $n \ge 1$, directly recalled from
`Cslib.Communication.ecomplexity_disjointness`. -/
theorem ecomplexityFun_disjFun {n : ℕ} (hn : 0 < n) :
    Protocol.ecomplexityFun (disjFun n) = n + 1 := by
  rw [disjFun_eq_disjointness]
  exact Cslib.Communication.ecomplexity_disjointness hn

/-- Mapping the output of a deterministic protocol by a function preserves tree depth. -/
private def mapProtocolOutput {X Y Z Z' : Type*} (h : Z → Z') :
    Protocol X Y Z → Protocol X Y Z'
  | .output z => .output (h z)
  | .alice s p₀ p₁ => .alice s (mapProtocolOutput h p₀) (mapProtocolOutput h p₁)
  | .bob s p₀ p₁ => .bob s (mapProtocolOutput h p₀) (mapProtocolOutput h p₁)

private theorem run_mapProtocolOutput {X Y Z Z' : Type*} (h : Z → Z')
    (p : Protocol X Y Z) (x : X) (y : Y) :
    (mapProtocolOutput h p).run x y = h (p.run x y) := by
  induction p with
  | output z => rfl
  | alice s p₀ p₁ ih₀ ih₁ | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [mapProtocolOutput, Protocol.run_alice, Protocol.run_bob]
    cases s _ <;> simp [ih₀, ih₁]

private theorem depth_mapProtocolOutput {X Y Z Z' : Type*} (h : Z → Z')
    (p : Protocol X Y Z) : (mapProtocolOutput h p).depth = p.depth := by
  induction p with
  | output z => rfl
  | alice s p₀ p₁ ih₀ ih₁ | bob s p₀ p₁ ih₀ ih₁ =>
    simp [mapProtocolOutput, ih₀, ih₁]

/-- Negating a Boolean function preserves its deterministic communication complexity. -/
theorem ecomplexityFun_not_eq {X Y : Type*} (f : X → Y → Bool) :
    Protocol.ecomplexityFun (fun x y ↦ !(f x y)) = Protocol.ecomplexityFun f := by
  have hle : ∀ g : X → Y → Bool,
      Protocol.ecomplexityFun (fun x y ↦ !(g x y)) ≤ Protocol.ecomplexityFun g := by
    intro g
    rw [Protocol.le_ecomplexityFun_iff]
    intro p hp
    refine (Protocol.ecomplexityFun_le_depth (p := mapProtocolOutput Bool.not p) ?_).trans ?_
    · funext x y
      rw [run_mapProtocolOutput, hp]
    · exact_mod_cast (depth_mapProtocolOutput Bool.not p).le
  refine le_antisymm (hle f) ?_
  have h2 := hle (fun x y ↦ !(f x y))
  have hfun : (fun x y ↦ !(!(f x y))) = f := by
    funext x y
    exact Bool.not_not (f x y)
  rwa [hfun] at h2

private theorem ecomplexityFun_swap_le {X Y Z : Type*} (g : X → Y → Z) :
    Protocol.ecomplexityFun (fun y x ↦ g x y) ≤ Protocol.ecomplexityFun g := by
  rw [Protocol.le_ecomplexityFun_iff]
  intro p hp
  refine (Protocol.ecomplexityFun_le_depth (p := p.swap) ?_).trans ?_
  · funext y x
    rw [Protocol.run_swap, hp]
  · exact_mod_cast p.depth_swap.le

/-- Exchanging Alice and Bob preserves deterministic communication complexity. -/
theorem ecomplexityFun_swap {X Y Z : Type*} (f : X → Y → Z) :
    Protocol.ecomplexityFun (fun y x ↦ f x y) = Protocol.ecomplexityFun f :=
  le_antisymm (ecomplexityFun_swap_le f) (ecomplexityFun_swap_le (fun y x ↦ f x y))

/-- The deterministic communication complexity of set intersection (`intersectsFun n`, the
complement of `disjFun n`) is $n + 1$ for every $n \ge 1$. -/
theorem ecomplexityFun_intersectsFun {n : ℕ} (hn : 0 < n) :
    Protocol.ecomplexityFun (intersectsFun n) = n + 1 := by
  rw [intersectsFun_eq_not_disjFun, ecomplexityFun_not_eq, ecomplexityFun_disjFun hn]

/-! ### Lemma `p:cc-lb`: From $k$-$Q$-hardness to $p$-pass streaming lower bounds -/

/-- Simulate a non-empty list of alternating `(Alice-chunk, Bob-chunk)` rounds starting from
state `q` using a `b`-bit encoding `enc` and its left inverse `dec`. -/
private def simChunks {σ α A B : Type*} (Aalg : Algorithm σ α Bool) (b : ℕ)
    (enc : σ → BitString b) (dec : BitString b → σ) :
    List ((A → List α) × (B → List α)) → σ → Protocol A B Bool
  | [], q => Protocol.output (Aalg.output q)
  | [(u, v)], q =>
      Protocol.aliceSend b (fun a ↦ enc (Aalg.stateFrom q (u a))) fun w ↦
        Protocol.bob (fun x ↦ Aalg.output (Aalg.stateFrom (dec w) (v x)))
          (Protocol.output false) (Protocol.output true)
  | (u, v) :: r :: rs, q =>
      Protocol.aliceSend b (fun a ↦ enc (Aalg.stateFrom q (u a))) fun w ↦
        Protocol.bobSend b (fun x ↦ enc (Aalg.stateFrom (dec w) (v x))) fun w' ↦
          simChunks Aalg b enc dec (r :: rs) (dec w')

private theorem depth_simChunks_le {σ α A B : Type*} (Aalg : Algorithm σ α Bool) (b : ℕ)
    (enc : σ → BitString b) (dec : BitString b → σ)
    (rounds : List ((A → List α) × (B → List α))) (hne : rounds ≠ []) (q : σ) :
    (simChunks Aalg b enc dec rounds q).depth ≤ (2 * rounds.length - 1) * b + 1 := by
  match rounds with
  | [] => exact absurd rfl hne
  | [(u, v)] =>
    refine (Protocol.depth_aliceSend_le (d := 1) fun _ ↦ by simp).trans ?_
    simp
  | (u, v) :: r :: rs =>
    have ih : ∀ q' : σ, (simChunks Aalg b enc dec (r :: rs) q').depth ≤
        (2 * (r :: rs).length - 1) * b + 1 := fun q' ↦
      depth_simChunks_le Aalg b enc dec (r :: rs) (List.cons_ne_nil r rs) q'
    have hstep : (simChunks Aalg b enc dec ((u, v) :: r :: rs) q).depth ≤
        b + (b + ((2 * (r :: rs).length - 1) * b + 1)) := by
      dsimp only [simChunks]
      exact Protocol.depth_aliceSend_le fun _ ↦ Protocol.depth_bobSend_le fun _ ↦ ih _
    refine hstep.trans ?_
    simp only [List.length_cons]
    have hsub : 2 * (rs.length + 1 + 1) - 1 = 2 * (rs.length + 1) - 1 + 2 := by omega
    rw [hsub]
    linarith

private theorem run_simChunks {σ α A B : Type*} (Aalg : Algorithm σ α Bool) (b : ℕ)
    (enc : σ → BitString b) (dec : BitString b → σ) (hdec : Function.LeftInverse dec enc)
    (rounds : List ((A → List α) × (B → List α))) (q : σ) (a : A) (x : B) :
    (simChunks Aalg b enc dec rounds q).run a x =
      Aalg.output (Aalg.stateFrom q ((rounds.map fun r ↦ r.1 a ++ r.2 x).flatten)) := by
  match rounds with
  | [] => simp [simChunks]
  | [(u, v)] =>
    simp only [simChunks, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output, hdec _,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      Algorithm.stateFrom_append]
    cases Aalg.output (Aalg.stateFrom (Aalg.stateFrom q (u a)) (v x)) <;> rfl
  | (u, v) :: r :: rs =>
    simp only [simChunks, Protocol.run_aliceSend, Protocol.run_bobSend, hdec _]
    rw [run_simChunks Aalg b enc dec hdec (r :: rs) _ a x]
    simp only [List.map_cons, List.flatten_cons, Algorithm.stateFrom_append]

/-- Lemma `p:cc-lb` (`main.tex:303`): if a streaming problem `P` is $k$-$Q$-hard ($k \ge 1$) and
`A` solves `P` in $p \ge 1$ passes using at most $2^s$ states ($s$ bits of space), then
$\mathrm{DCC}(Q) \le 2 k p s$. -/
theorem ecomplexityFun_le_of_isKHard {σ α A B : Type*} [Fintype σ]
    {k p s : ℕ} (hk : 0 < k) (hp : 0 < p)
    {P : StreamingProblem α} {Q : A → B → Bool} (hhard : IsKHard k P Q)
    (Aalg : Algorithm σ α Bool) (hcard : Fintype.card σ ≤ 2 ^ s)
    (hsol : SolvesInPasses Aalg p P) :
    Protocol.ecomplexityFun Q ≤ (2 * k * p * s : ℕ) := by
  rcases isKHard_iff.mp hhard with ⟨f, g, hfg⟩
  have hsol' := solvesInPasses_iff.mp hsol
  have hQeq : ∀ a b, Aalg.run (repeatStream p (interleaveStreams f g a b)) = Q a b := by
    intro a b
    have hdom := (hfg a b).1
    have hiff := (hsol' _ hdom).trans (hfg a b).2
    cases h1 : Aalg.run (repeatStream p (interleaveStreams f g a b)) <;>
      cases h2 : Q a b <;> simp_all
  by_cases hs : s = 0
  · subst hs
    have hsub : Subsingleton σ := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hcard)
    have hconst : ∀ a b, Q a b = Aalg.output Aalg.init := by
      intro a b
      rw [← hQeq a b]
      change Aalg.output (Aalg.state _) = Aalg.output Aalg.init
      rw [Subsingleton.elim (Aalg.state _) Aalg.init]
    refine (Protocol.ecomplexityFun_le_depth (p := Protocol.output (Aalg.output Aalg.init))
      (funext₂ fun a b ↦ (hconst a b).symm)).trans ?_
    simp
  · have hspos : 1 ≤ s := Nat.pos_of_ne_zero hs
    have hcard' : Fintype.card σ ≤ Fintype.card (BitString s) := by
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hcard'
    have : Nonempty σ := ⟨Aalg.init⟩
    let dec : BitString s → σ := Function.invFun enc
    have hdec : Function.LeftInverse dec enc := Function.leftInverse_invFun enc.injective
    let onePass : List ((A → List α) × (B → List α)) :=
      (List.finRange k).map fun i ↦ (f i, g i)
    let rounds : List ((A → List α) × (B → List α)) :=
      (List.replicate p onePass).flatten
    have hlen : rounds.length = p * k := by
      simp [rounds, onePass]
    have hne : rounds ≠ [] := by
      intro h
      have : p * k = 0 := by rw [← hlen, h]; rfl
      exact Nat.ne_of_gt (Nat.mul_pos hp hk) this
    have hflat : ∀ a b, (rounds.map fun r ↦ r.1 a ++ r.2 b).flatten =
        repeatStream p (interleaveStreams f g a b) := by
      intro a b
      rw [repeatStream_eq_flatten_replicate, interleaveStreams_eq]
      simp only [rounds, onePass, List.map_flatten, List.map_replicate, List.map_map,
        List.flatten_flatten]
      rfl
    let prot := simChunks Aalg s enc dec rounds Aalg.init
    have hrun : prot.run = Q := by
      funext a b
      rw [run_simChunks Aalg s enc dec hdec rounds Aalg.init a b, hflat a b]
      exact hQeq a b
    have hdepth : prot.depth ≤ 2 * k * p * s := by
      have h1 := depth_simChunks_le Aalg s enc dec rounds hne Aalg.init
      rw [hlen] at h1
      have hpk : 1 ≤ p * k := Nat.mul_pos hp hk
      have h2 : (2 * (p * k) - 1) * s + 1 ≤ 2 * (p * k) * s := by
        have : (2 * (p * k) - 1) * s + s = 2 * (p * k) * s := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      calc
        prot.depth ≤ (2 * (p * k) - 1) * s + 1 := h1
        _ ≤ 2 * (p * k) * s := h2
        _ = 2 * k * p * s := by ring
    exact (Protocol.ecomplexityFun_le_depth hrun).trans (by exact_mod_cast hdepth)

/-- Lemma `p:cc-lb` (`main.tex:303`) stated in terms of `SolvableInSpace`. -/
theorem ecomplexityFun_le_of_solvableInSpace_of_isKHard {α A B : Type*}
    {k p s : ℕ} (hk : 0 < k) (hp : 0 < p)
    {P : StreamingProblem α} {Q : A → B → Bool} (hhard : IsKHard k P Q)
    (hsol : SolvableInSpace P p s) :
    Protocol.ecomplexityFun Q ≤ (2 * k * p * s : ℕ) := by
  rcases solvableInSpace_iff.mp hsol with ⟨m, Aalg, hm, hA⟩
  exact ecomplexityFun_le_of_isKHard hk hp hhard Aalg (by simpa using hm) hA

/-- Lemma `p:cc-lb` (`main.tex:303`) in real division form: every $p$-pass algorithm for a
$k$-$Q$-hard streaming problem requires at least $\mathrm{DCC}(Q) / (2 k p)$ bits of space. -/
theorem dcc_div_le_of_isKHard {α A B : Type*} {k p s d : ℕ} (hk : 0 < k) (hp : 0 < p)
    {P : StreamingProblem α} {Q : A → B → Bool} (hhard : IsKHard k P Q)
    (hdcc : (d : ℕ∞) ≤ Protocol.ecomplexityFun Q) (hsol : SolvableInSpace P p s) :
    (d : ℝ) / (2 * (k : ℝ) * (p : ℝ)) ≤ (s : ℝ) := by
  have hle : (d : ℕ∞) ≤ (2 * k * p * s : ℕ) :=
    hdcc.trans (ecomplexityFun_le_of_solvableInSpace_of_isKHard hk hp hhard hsol)
  have hnat : d ≤ 2 * k * p * s := by exact_mod_cast hle
  have hpos : (0 : ℝ) < 2 * (k : ℝ) * (p : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hreal : (d : ℝ) ≤ (2 * k * p * s : ℕ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith

/-- Corollary of Lemma `p:cc-lb` for $k$-`intersectsFun n`-hard streaming problems:
every $p$-pass algorithm requires at least $(n + 1) / (2 k p)$ bits of space. -/
theorem le_two_mul_mul_mul_of_isKHard_intersects {α : Type*} {k p s n : ℕ}
    (hk : 0 < k) (hp : 0 < p) (hn : 0 < n) {P : StreamingProblem α}
    (hhard : IsKHard k P (intersectsFun n)) (hsol : SolvableInSpace P p s) :
    n + 1 ≤ 2 * k * p * s := by
  have hle := ecomplexityFun_le_of_solvableInSpace_of_isKHard hk hp hhard hsol
  rw [ecomplexityFun_intersectsFun hn] at hle
  exact_mod_cast hle

/-! ### Section 2.3: Complement and reverse symmetries -/

/-- Transform a streaming algorithm on `Fin n` by complementing every incoming symbol. -/
private def complementAlg {σ : Type*} {n : ℕ} (A : Algorithm σ (Fin n) Bool) :
    Algorithm σ (Fin n) Bool where
  init := A.init
  update q x := A.update q x.rev
  output := A.output

private theorem stateFrom_complementAlg {σ : Type*} {n : ℕ} (A : Algorithm σ (Fin n) Bool)
    (q : σ) (s : List (Fin n)) :
    (complementAlg A).stateFrom q s = A.stateFrom q (s.map Fin.rev) := by
  induction s generalizing q with
  | nil => rfl
  | cons a s ih => exact ih (A.update q a.rev)

/-- Complementing the pattern preserves $p$-pass solvability with the exact same space bound. -/
theorem solvableInSpace_complement_ppm_iff {k n p b : ℕ} (π : Equiv.Perm (Fin k)) :
    SolvableInSpace (ppmProblem (permComplement π) n) p b ↔
      SolvableInSpace (ppmProblem π n) p b := by
  have hdir : ∀ (σ : Equiv.Perm (Fin k)),
      SolvableInSpace (ppmProblem σ n) p b →
      SolvableInSpace (ppmProblem (permComplement σ) n) p b := by
    intro σ h
    rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hsol⟩
    refine solvableInSpace_iff.mpr ⟨m, complementAlg A, hm, solvesInPasses_iff.mpr fun τ hτ ↦ ?_⟩
    have hτ' : IsPermStream n τ := mem_ppmProblem_domain.mp hτ
    have hrun : (complementAlg A).run (repeatStream p τ) =
        A.run (repeatStream p (τ.map Fin.rev)) := by
      rw [Algorithm.run, Algorithm.state, stateFrom_complementAlg, map_repeatStream]
      rfl
    rw [hrun, solvesInPasses_iff.mp hsol (τ.map Fin.rev) (mem_ppmProblem_domain.mpr hτ'.map_rev),
      mem_ppmProblem_yes, mem_ppmProblem_yes]
    simp only [hτ', hτ'.map_rev, true_and, containsPattern_complement_iff]
  exact ⟨fun h ↦ by simpa [permComplement_complement] using hdir (permComplement π) h, hdir π⟩

/-- Complementing the pattern preserves $p$-pass solvability for `SequencePPM`. -/
theorem solvableInSpace_complement_seqPpm_iff {k n p b : ℕ} (π : Equiv.Perm (Fin k)) :
    SolvableInSpace (seqPpmProblem (permComplement π) n) p b ↔
      SolvableInSpace (seqPpmProblem π n) p b := by
  have hdir : ∀ (σ : Equiv.Perm (Fin k)),
      SolvableInSpace (seqPpmProblem σ n) p b →
      SolvableInSpace (seqPpmProblem (permComplement σ) n) p b := by
    intro σ h
    rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hsol⟩
    refine solvableInSpace_iff.mpr ⟨m, complementAlg A, hm, solvesInPasses_iff.mpr fun τ hτ ↦ ?_⟩
    have hτ' : IsSeqStream n τ := mem_seqPpmProblem_domain.mp hτ
    have hrun : (complementAlg A).run (repeatStream p τ) =
        A.run (repeatStream p (τ.map Fin.rev)) := by
      rw [Algorithm.run, Algorithm.state, stateFrom_complementAlg, map_repeatStream]
      rfl
    rw [hrun, solvesInPasses_iff.mp hsol (τ.map Fin.rev) (mem_seqPpmProblem_domain.mpr hτ'.map_rev),
      mem_seqPpmProblem_yes, mem_seqPpmProblem_yes]
    simp only [hτ', hτ'.map_rev, true_and, containsPattern_complement_iff]
  exact ⟨fun h ↦ by simpa [permComplement_complement] using hdir (permComplement π) h, hdir π⟩

/-- Lemma `p:complement` (`main.tex:318`) for `PPM` (generalized to any number of passes `p`):
the space complexities of $\pi\text{-}\mathrm{PPM}_n$ and
$\pi^{\mathrm{c}}\text{-}\mathrm{PPM}_n$ are equal. -/
theorem minPassSpace_complement_ppm {k : ℕ} (π : Equiv.Perm (Fin k)) (n p : ℕ) :
    minPassSpace (ppmProblem (permComplement π) n) p = minPassSpace (ppmProblem π n) p :=
  minPassSpace_congr fun _ ↦ solvableInSpace_complement_ppm_iff π

/-- Lemma `p:complement` (`main.tex:318`) for 1-pass `PPM`. -/
theorem minSpace_complement_ppm {k : ℕ} (π : Equiv.Perm (Fin k)) (n : ℕ) :
    minSpace (ppmProblem (permComplement π) n) = minSpace (ppmProblem π n) := by
  rw [minSpace_eq_minPassSpace_one, minSpace_eq_minPassSpace_one]
  exact minPassSpace_complement_ppm π n 1

/-- Lemma `p:complement` (`main.tex:318`) for `SequencePPM` (generalized to `p` passes). -/
theorem minPassSpace_complement_seqPpm {k : ℕ} (π : Equiv.Perm (Fin k)) (n p : ℕ) :
    minPassSpace (seqPpmProblem (permComplement π) n) p =
      minPassSpace (seqPpmProblem π n) p :=
  minPassSpace_congr fun _ ↦ solvableInSpace_complement_seqPpm_iff π

/-- Lemma `p:complement` (`main.tex:318`) for 1-pass `SequencePPM`. -/
theorem minSpace_complement_seqPpm {k : ℕ} (π : Equiv.Perm (Fin k)) (n : ℕ) :
    minSpace (seqPpmProblem (permComplement π) n) = minSpace (seqPpmProblem π n) := by
  rw [minSpace_eq_minPassSpace_one, minSpace_eq_minPassSpace_one]
  exact minPassSpace_complement_seqPpm π n 1

/-- Complementing the pattern preserves $k$-$Q$-hardness for `PPM`. -/
theorem isKHard_complement_ppm {k r n : ℕ} {A B : Type*} {π : Equiv.Perm (Fin k)}
    {Q : A → B → Bool} (h : IsKHard r (ppmProblem π n) Q) :
    IsKHard r (ppmProblem (permComplement π) n) Q := by
  rcases isKHard_iff.mp h with ⟨f, g, hfg⟩
  refine isKHard_iff.mpr ⟨fun i a ↦ (f i a).map Fin.rev, fun i b ↦ (g i b).map Fin.rev,
    fun a b ↦ ?_⟩
  rw [← map_interleaveStreams]
  have hdom : IsPermStream n (interleaveStreams f g a b) := mem_ppmProblem_domain.mp (hfg a b).1
  refine ⟨mem_ppmProblem_domain.mpr hdom.map_rev, ?_⟩
  rw [mem_ppmProblem_yes]
  simp only [hdom.map_rev, true_and, containsPattern_complement_iff, List.map_map]
  have hcomp : (Fin.rev : Fin n → Fin n) ∘ Fin.rev = id := funext Fin.rev_rev
  rw [hcomp, List.map_id]
  have h2 := (hfg a b).2
  rw [mem_ppmProblem_yes] at h2
  simpa [hdom] using h2

/-- Complementing the pattern preserves $k$-$Q$-hardness for `SequencePPM`. -/
theorem isKHard_complement_seqPpm {k r n : ℕ} {A B : Type*} {π : Equiv.Perm (Fin k)}
    {Q : A → B → Bool} (h : IsKHard r (seqPpmProblem π n) Q) :
    IsKHard r (seqPpmProblem (permComplement π) n) Q := by
  rcases isKHard_iff.mp h with ⟨f, g, hfg⟩
  refine isKHard_iff.mpr ⟨fun i a ↦ (f i a).map Fin.rev, fun i b ↦ (g i b).map Fin.rev,
    fun a b ↦ ?_⟩
  rw [← map_interleaveStreams]
  have hdom : IsSeqStream n (interleaveStreams f g a b) := mem_seqPpmProblem_domain.mp (hfg a b).1
  refine ⟨mem_seqPpmProblem_domain.mpr hdom.map_rev, ?_⟩
  rw [mem_seqPpmProblem_yes]
  simp only [hdom.map_rev, true_and, containsPattern_complement_iff, List.map_map]
  have hcomp : (Fin.rev : Fin n → Fin n) ∘ Fin.rev = id := funext Fin.rev_rev
  rw [hcomp, List.map_id]
  have h2 := (hfg a b).2
  rw [mem_seqPpmProblem_yes] at h2
  simpa [hdom] using h2

/-- Observation `p:cc-hard-reverse` (`main.tex:329`), exact general statement: reversing the
pattern transposes Alice and Bob, turning $k$-$Q$-hardness of $\pi\text{-}\mathrm{PPM}_n$ into
$k$-$Q^{\top}$-hardness of $\pi^{\mathrm{R}}\text{-}\mathrm{PPM}_n$. -/
theorem isKHard_reverse_ppm_transpose {k r n : ℕ} {A B : Type*} {π : Equiv.Perm (Fin k)}
    {Q : A → B → Bool} (h : IsKHard r (ppmProblem π n) Q) :
    IsKHard r (ppmProblem (permReverse π) n) (fun b a ↦ Q a b) := by
  rcases isKHard_iff.mp h with ⟨f, g, hfg⟩
  refine isKHard_iff.mpr ⟨fun i b ↦ (g i.rev b).reverse, fun i a ↦ (f i.rev a).reverse,
    fun b a ↦ ?_⟩
  rw [← reverse_interleaveStreams]
  have hdom : IsPermStream n (interleaveStreams f g a b) := mem_ppmProblem_domain.mp (hfg a b).1
  refine ⟨mem_ppmProblem_domain.mpr hdom.reverse, ?_⟩
  rw [mem_ppmProblem_yes]
  simp only [hdom.reverse, true_and, containsPattern_reverse_iff, List.reverse_reverse]
  have h2 := (hfg a b).2
  rw [mem_ppmProblem_yes] at h2
  simpa [hdom] using h2

/-- Observation `p:cc-hard-reverse` (`main.tex:329`) for symmetric communication problems $Q$
(such as `disjFun n` and `intersectsFun n`): $k$-$Q$-hardness of $\pi\text{-}\mathrm{PPM}_n$
implies $k$-$Q$-hardness of $\pi^{\mathrm{R}}\text{-}\mathrm{PPM}_n$. -/
theorem isKHard_reverse_ppm_of_symm {k r n : ℕ} {A : Type*} {π : Equiv.Perm (Fin k)}
    {Q : A → A → Bool} (hsym : ∀ a b, Q b a = Q a b)
    (h : IsKHard r (ppmProblem π n) Q) :
    IsKHard r (ppmProblem (permReverse π) n) Q := by
  have h' := isKHard_reverse_ppm_transpose h
  have hfun : (fun b a ↦ Q a b) = Q := funext₂ fun b a ↦ hsym b a
  rwa [hfun] at h'

/-- Reversing the pattern transposes Alice and Bob for `SequencePPM`. -/
theorem isKHard_reverse_seqPpm_transpose {k r n : ℕ} {A B : Type*} {π : Equiv.Perm (Fin k)}
    {Q : A → B → Bool} (h : IsKHard r (seqPpmProblem π n) Q) :
    IsKHard r (seqPpmProblem (permReverse π) n) (fun b a ↦ Q a b) := by
  rcases isKHard_iff.mp h with ⟨f, g, hfg⟩
  refine isKHard_iff.mpr ⟨fun i b ↦ (g i.rev b).reverse, fun i a ↦ (f i.rev a).reverse,
    fun b a ↦ ?_⟩
  rw [← reverse_interleaveStreams]
  have hdom : IsSeqStream n (interleaveStreams f g a b) := mem_seqPpmProblem_domain.mp (hfg a b).1
  refine ⟨mem_seqPpmProblem_domain.mpr hdom.reverse, ?_⟩
  rw [mem_seqPpmProblem_yes]
  simp only [hdom.reverse, true_and, containsPattern_reverse_iff, List.reverse_reverse]
  have h2 := (hfg a b).2
  rw [mem_seqPpmProblem_yes] at h2
  simpa [hdom] using h2

/-- Reversing the pattern preserves $k$-$Q$-hardness of `SequencePPM` for symmetric $Q$. -/
theorem isKHard_reverse_seqPpm_of_symm {k r n : ℕ} {A : Type*} {π : Equiv.Perm (Fin k)}
    {Q : A → A → Bool} (hsym : ∀ a b, Q b a = Q a b)
    (h : IsKHard r (seqPpmProblem π n) Q) :
    IsKHard r (seqPpmProblem (permReverse π) n) Q := by
  have h' := isKHard_reverse_seqPpm_transpose h
  have hfun : (fun b a ↦ Q a b) = Q := funext₂ fun b a ↦ hsym b a
  rwa [hfun] at h'

/-! ### Counterexample to literal Observation `p:cc-hard-reverse` for asymmetric `Q` -/

private theorem containsPattern_pat3214_iff {α : Type*} [LinearOrder α] (τ : List α) :
    ContainsPattern pat3214 τ ↔
      ∃ i₀ i₁ i₂ i₃ : Fin τ.length,
        i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ τ[i₂] < τ[i₁] ∧ τ[i₁] < τ[i₀] ∧ τ[i₀] < τ[i₃] := by
  rw [containsPattern_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide), f.strictMono (by decide),
      f.strictMono (by decide), (hf 2 1).mp (by decide), (hf 1 0).mp (by decide),
      (hf 0 3).mp (by decide)⟩
  · rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv1, hv2, hv3⟩
    let f : Fin 4 ↪o Fin τ.length :=
      OrderEmbedding.ofStrictMono ![i₀, i₁, i₂, i₃] fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          simp_all [h01.trans h12, h12.trans h23, (h01.trans h12).trans h23]
    have hf : ∀ a : Fin 4, f a = ![i₀, i₁, i₂, i₃] a := fun _ ↦ rfl
    have hpat : ∀ x y : Fin 4, pat3214 x < pat3214 y ↔
        (![2, 1, 0, 3] : Fin 4 → Fin 4) x < ![2, 1, 0, 3] y := by decide
    refine ⟨f, fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;>
      simp only [hf, hpat, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceLT, Fin.reduceFinMk,
        false_iff, true_iff, not_lt, lt_self_iff_false]
    all_goals first
      | exact hv1 | exact hv2 | exact hv3
      | exact hv1.trans hv2 | exact hv2.trans hv3 | exact (hv1.trans hv2).trans hv3
      | exact hv1.le | exact hv2.le | exact hv3.le
      | exact (hv1.trans hv2).le | exact (hv2.trans hv3).le
      | exact ((hv1.trans hv2).trans hv3).le

private theorem containsPattern_pat4123_iff {α : Type*} [LinearOrder α] (τ : List α) :
    ContainsPattern pat4123 τ ↔
      ∃ i₀ i₁ i₂ i₃ : Fin τ.length,
        i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ τ[i₁] < τ[i₂] ∧ τ[i₂] < τ[i₃] ∧ τ[i₃] < τ[i₀] := by
  rw [containsPattern_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide), f.strictMono (by decide),
      f.strictMono (by decide), (hf 1 2).mp (by decide), (hf 2 3).mp (by decide),
      (hf 3 0).mp (by decide)⟩
  · rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv1, hv2, hv3⟩
    let f : Fin 4 ↪o Fin τ.length :=
      OrderEmbedding.ofStrictMono ![i₀, i₁, i₂, i₃] fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          simp_all [h01.trans h12, h12.trans h23, (h01.trans h12).trans h23]
    have hf : ∀ a : Fin 4, f a = ![i₀, i₁, i₂, i₃] a := fun _ ↦ rfl
    have hpat : ∀ x y : Fin 4, pat4123 x < pat4123 y ↔
        (![3, 0, 1, 2] : Fin 4 → Fin 4) x < ![3, 0, 1, 2] y := by decide
    refine ⟨f, fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;>
      simp only [hf, hpat, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceLT, Fin.reduceFinMk,
        false_iff, true_iff, not_lt, lt_self_iff_false]
    all_goals first
      | exact hv1 | exact hv2 | exact hv3
      | exact hv1.trans hv2 | exact hv2.trans hv3 | exact (hv1.trans hv2).trans hv3
      | exact hv1.le | exact hv2.le | exact hv3.le
      | exact (hv1.trans hv2).le | exact (hv2.trans hv3).le
      | exact ((hv1.trans hv2).trans hv3).le

private def ceAlice4123 : Fin 5 → List (Fin 7)
  | ⟨0, _⟩ => [0, 3, 6]
  | ⟨1, _⟩ => [0, 6, 3]
  | ⟨2, _⟩ => [3, 0, 6]
  | ⟨3, _⟩ => [3, 6, 0]
  | ⟨4, _⟩ => [6, 0, 3]

private def ceBob4123 : Fin 6 → List (Fin 7)
  | ⟨0, _⟩ => [1, 2, 4, 5]
  | ⟨1, _⟩ => [1, 5, 4, 2]
  | ⟨2, _⟩ => [2, 1, 5, 4]
  | ⟨3, _⟩ => [4, 1, 5, 2]
  | ⟨4, _⟩ => [4, 2, 1, 5]
  | ⟨5, _⟩ => [5, 4, 2, 1]

private def ceHas4123 (τ : List (Fin 7)) : Bool :=
  decide (∃ i₀ i₁ i₂ i₃ : Fin τ.length,
    i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ τ[i₁] < τ[i₂] ∧ τ[i₂] < τ[i₃] ∧ τ[i₃] < τ[i₀])

private def ceQ4123 (a : Fin 5) (b : Fin 6) : Bool :=
  ceHas4123 (ceAlice4123 a ++ ceBob4123 b)

private theorem ceQ4123_rows_inj :
    Function.Injective (fun a : Fin 5 ↦ fun b : Fin 6 ↦ ceQ4123 a b) := by
  intro a₁ a₂ h
  have h' : ∀ b : Fin 6, ceQ4123 a₁ b = ceQ4123 a₂ b := congrFun h
  have hdec : ∀ x y : Fin 5, (∀ b : Fin 6, ceQ4123 x b = ceQ4123 y b) → x = y := by decide
  exact hdec a₁ a₂ h'

private theorem ceQ4123_cols_inj :
    Function.Injective (fun b : Fin 6 ↦ fun a : Fin 5 ↦ ceQ4123 a b) := by
  intro b₁ b₂ h
  have h' : ∀ a : Fin 5, ceQ4123 a b₁ = ceQ4123 a b₂ := congrFun h
  have hdec : ∀ x y : Fin 6, (∀ a : Fin 5, ceQ4123 a x = ceQ4123 a y) → x = y := by decide
  exact hdec b₁ b₂ h'

/-- Helper: for any 3-element suffix `{v₀ < v₁ < v₂}`, swapping `[v₀, v₁, v₂]` and `[v₀, v₂, v₁]`
does not change whether `α ++ β` contains `3214`. -/
private theorem pat3214_suffix3_equiv {α : List (Fin 7)} {v₀ v₁ v₂ : Fin 7}
    (h01 : v₀ < v₁) (h12 : v₁ < v₂) :
    ContainsPattern pat3214 (α ++ [v₀, v₁, v₂]) ↔
      ContainsPattern pat3214 (α ++ [v₀, v₂, v₁]) := by
  have h02 : v₀ < v₂ := h01.trans h12
  have hdir : ∀ (b₁ b₂ : List (Fin 7)) (hb1 : b₁.length = 3) (hb2 : b₂.length = 3),
      (∀ k : Fin 3, v₀ ≤ b₁[k.val]'(by omega) ∧ b₁[k.val]'(by omega) ≤ v₂) →
      b₂[0]'(by omega) = v₀ →
      (∃ r : Fin 3, 0 < r.val ∧ b₂[r.val]'(by omega) = v₂) →
      (¬ b₁[1]'(by omega) < b₁[0]'(by omega)) →
      ContainsPattern pat3214 (α ++ b₁) → ContainsPattern pat3214 (α ++ b₂) := by
    intro b₁ b₂ hb1 hb2 hbounds hb20 ⟨r, hr0, hbr⟩ hnot10 hpat
    rw [containsPattern_pat3214_iff] at hpat ⊢
    rcases hpat with ⟨i₀, i₁, i₂, i₃, hi01, hi12, hi23, hv1, hv2, hv3⟩
    have hlen1 : (α ++ b₁).length = α.length + 3 := by simp [hb1]
    have hlen2 : (α ++ b₂).length = α.length + 3 := by simp [hb2]
    have hi0lt : i₀.val < α.length + 3 := by omega
    have hi1lt : i₁.val < α.length + 3 := by omega
    have hi2lt : i₂.val < α.length + 3 := by omega
    have hi3lt : i₃.val < α.length + 3 := by omega
    by_cases h3 : i₃.val < α.length
    · have h2 : i₂.val < α.length := lt_trans hi23 h3
      have h1 : i₁.val < α.length := lt_trans hi12 h2
      have h0 : i₀.val < α.length := lt_trans hi01 h1
      refine ⟨⟨i₀.val, by omega⟩, ⟨i₁.val, by omega⟩, ⟨i₂.val, by omega⟩, ⟨i₃.val, by omega⟩,
        hi01, hi12, hi23, ?_, ?_, ?_⟩
      · simpa [Fin.getElem_fin, List.getElem_append_left h2, List.getElem_append_left h1] using hv1
      · simpa [Fin.getElem_fin, List.getElem_append_left h1, List.getElem_append_left h0] using hv2
      · simpa [Fin.getElem_fin, List.getElem_append_left h0, List.getElem_append_left h3] using hv3
    · by_cases h2 : i₂.val < α.length
      · have h1 : i₁.val < α.length := lt_trans hi12 h2
        have h0 : i₀.val < α.length := lt_trans hi01 h1
        have hv3_le : (α ++ b₁)[i₃.val] ≤ v₂ := by
          rw [List.getElem_append_right (by omega)]
          exact (hbounds ⟨i₃.val - α.length, by omega⟩).2
        refine ⟨⟨i₀.val, by omega⟩, ⟨i₁.val, by omega⟩, ⟨i₂.val, by omega⟩,
          ⟨α.length + r.val, by omega⟩, hi01, hi12,
          by change i₂.val < α.length + r.val; omega, ?_, ?_, ?_⟩
        · simpa [Fin.getElem_fin, List.getElem_append_left h2,
            List.getElem_append_left h1] using hv1
        · simpa [Fin.getElem_fin, List.getElem_append_left h1,
            List.getElem_append_left h0] using hv2
        · have hv3' : α[i₀.val]'h0 < v₂ := lt_of_lt_of_le (by
            simpa [Fin.getElem_fin, List.getElem_append_left h0] using hv3) hv3_le
          simp only [Fin.getElem_fin, List.getElem_append_left h0,
            List.getElem_append_right (Nat.le_add_right α.length r.val),
            Nat.add_sub_cancel_left, hbr]
          exact hv3'
      · by_cases h1 : i₁.val < α.length
        · have h0 : i₀.val < α.length := lt_trans hi01 h1
          have hv2_ge : v₀ ≤ (α ++ b₁)[i₂.val] := by
            rw [List.getElem_append_right (by omega)]
            exact (hbounds ⟨i₂.val - α.length, by omega⟩).1
          have hv3_le : (α ++ b₁)[i₃.val] ≤ v₂ := by
            rw [List.getElem_append_right (by omega)]
            exact (hbounds ⟨i₃.val - α.length, by omega⟩).2
          refine ⟨⟨i₀.val, by omega⟩, ⟨i₁.val, by omega⟩, ⟨α.length, by omega⟩,
            ⟨α.length + r.val, by omega⟩, hi01, by change i₁.val < α.length; omega,
            by change α.length < α.length + r.val; omega, ?_, ?_, ?_⟩
          · have hv1' : v₀ < α[i₁.val]'h1 := lt_of_le_of_lt hv2_ge (by
              simpa [Fin.getElem_fin, List.getElem_append_left h1] using hv1)
            simp only [Fin.getElem_fin, List.getElem_append_left h1,
              List.getElem_append_right le_rfl, Nat.sub_self, hb20]
            exact hv1'
          · simpa [Fin.getElem_fin, List.getElem_append_left h1,
              List.getElem_append_left h0] using hv2
          · have hv3' : α[i₀.val]'h0 < v₂ := lt_of_lt_of_le (by
              simpa [Fin.getElem_fin, List.getElem_append_left h0] using hv3) hv3_le
            simp only [Fin.getElem_fin, List.getElem_append_left h0,
              List.getElem_append_right (Nat.le_add_right α.length r.val),
              Nat.add_sub_cancel_left, hbr]
            exact hv3'
        · exfalso
          have hlt12 : i₁.val < i₂.val := hi12
          have hlt23 : i₂.val < i₃.val := hi23
          have hi1_eq : i₁.val = α.length := by omega
          have hi2_eq : i₂.val = α.length + 1 := by omega
          have hv1' : b₁[1]'(by omega) < b₁[0]'(by omega) := by
            simpa [Fin.getElem_fin, hi1_eq, hi2_eq, List.getElem_append_right le_rfl,
              List.getElem_append_right (Nat.le_succ α.length)] using hv1
          exact hnot10 hv1'
  constructor
  · refine hdir [v₀, v₁, v₂] [v₀, v₂, v₁] rfl rfl ?_ rfl ⟨⟨1, by decide⟩, by decide, rfl⟩
      (not_lt_of_gt h01)
    intro k; fin_cases k <;> simp [h01.le, h12.le, h02.le]
  · refine hdir [v₀, v₂, v₁] [v₀, v₁, v₂] rfl rfl ?_ rfl ⟨⟨2, by decide⟩, by decide, rfl⟩
      (not_lt_of_gt h02)
    intro k; fin_cases k <;> simp [h01.le, h12.le, h02.le]

/-- Shared transfer helper for 3-element prefixes avoiding `321`. -/
private theorem pat3214_prefix3_transfer {β p₁ p₂ : List (Fin 7)}
    (hp1 : p₁.length = 3) (hp2 : p₂.length = 3)
    (hmem : ∀ x ∈ p₁, x ∈ p₂)
    (hpair : ∀ i j : Fin 3, i < j → p₁[j.val]'(by omega) < p₁[i.val]'(by omega) →
      ∃ i' j' : Fin 3, i' < j' ∧ p₂[i'.val]'(by omega) ≤ p₁[i.val]'(by omega) ∧
        p₁[j.val]'(by omega) ≤ p₂[j'.val]'(by omega) ∧
        p₂[j'.val]'(by omega) < p₂[i'.val]'(by omega))
    (hno3 : ∀ i₀ i₁ i₂ : Fin 3, i₀ < i₁ → i₁ < i₂ →
      ¬(p₁[i₂.val]'(by omega) < p₁[i₁.val]'(by omega) ∧
        p₁[i₁.val]'(by omega) < p₁[i₀.val]'(by omega)))
    (hpat : ContainsPattern pat3214 (p₁ ++ β)) :
    ContainsPattern pat3214 (p₂ ++ β) := by
  rw [containsPattern_pat3214_iff] at hpat ⊢
  rcases hpat with ⟨i₀, i₁, i₂, i₃, hi01, hi12, hi23, hv1, hv2, hv3⟩
  have hlen1 : (p₁ ++ β).length = 3 + β.length := by simp [hp1]
  have hlen2 : (p₂ ++ β).length = 3 + β.length := by simp [hp2]
  have hi0lt : i₀.val < 3 + β.length := by omega
  have hi1lt : i₁.val < 3 + β.length := by omega
  have hi2lt : i₂.val < 3 + β.length := by omega
  have hi3lt : i₃.val < 3 + β.length := by omega
  by_cases h0 : 3 ≤ i₀.val
  · have h1 : 3 ≤ i₁.val := le_trans h0 (le_of_lt hi01)
    have h2 : 3 ≤ i₂.val := le_trans h1 (le_of_lt hi12)
    have h3 : 3 ≤ i₃.val := le_trans h2 (le_of_lt hi23)
    refine ⟨⟨i₀.val, by omega⟩, ⟨i₁.val, by omega⟩, ⟨i₂.val, by omega⟩, ⟨i₃.val, by omega⟩,
      hi01, hi12, hi23, ?_, ?_, ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_append_right (by omega : p₁.length ≤ i₂.val),
        List.getElem_append_right (by omega : p₁.length ≤ i₁.val), hp1] at hv1
      simpa [Fin.getElem_fin, List.getElem_append_right (by omega : p₂.length ≤ i₂.val),
        List.getElem_append_right (by omega : p₂.length ≤ i₁.val), hp2] using hv1
    · simp only [Fin.getElem_fin, List.getElem_append_right (by omega : p₁.length ≤ i₁.val),
        List.getElem_append_right (by omega : p₁.length ≤ i₀.val), hp1] at hv2
      simpa [Fin.getElem_fin, List.getElem_append_right (by omega : p₂.length ≤ i₁.val),
        List.getElem_append_right (by omega : p₂.length ≤ i₀.val), hp2] using hv2
    · simp only [Fin.getElem_fin, List.getElem_append_right (by omega : p₁.length ≤ i₀.val),
        List.getElem_append_right (by omega : p₁.length ≤ i₃.val), hp1] at hv3
      simpa [Fin.getElem_fin, List.getElem_append_right (by omega : p₂.length ≤ i₀.val),
        List.getElem_append_right (by omega : p₂.length ≤ i₃.val), hp2] using hv3
  · by_cases h1 : 3 ≤ i₁.val
    · have h2 : 3 ≤ i₂.val := le_trans h1 (le_of_lt hi12)
      have h3 : 3 ≤ i₃.val := le_trans h2 (le_of_lt hi23)
      have hx : p₁[i₀.val]'(by omega) ∈ p₂ := hmem _ (List.getElem_mem _)
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hx
      refine ⟨⟨k, by omega⟩, ⟨i₁.val, by omega⟩, ⟨i₂.val, by omega⟩, ⟨i₃.val, by omega⟩,
        by change k < i₁.val; omega, hi12, hi23, ?_, ?_, ?_⟩
      · simp only [Fin.getElem_fin, List.getElem_append_right (by omega : p₁.length ≤ i₂.val),
          List.getElem_append_right (by omega : p₁.length ≤ i₁.val), hp1] at hv1
        simpa [Fin.getElem_fin, List.getElem_append_right (by omega : p₂.length ≤ i₂.val),
          List.getElem_append_right (by omega : p₂.length ≤ i₁.val), hp2] using hv1
      · simp only [Fin.getElem_fin, List.getElem_append_left (by omega : i₀.val < p₁.length),
          List.getElem_append_right (by omega : p₁.length ≤ i₁.val), hp1] at hv2
        simpa [Fin.getElem_fin, List.getElem_append_left hk,
          List.getElem_append_right (by omega : p₂.length ≤ i₁.val), hp2, hkeq] using hv2
      · simp only [Fin.getElem_fin, List.getElem_append_left (by omega : i₀.val < p₁.length),
          List.getElem_append_right (by omega : p₁.length ≤ i₃.val), hp1] at hv3
        simpa [Fin.getElem_fin, List.getElem_append_left hk,
          List.getElem_append_right (by omega : p₂.length ≤ i₃.val), hp2, hkeq] using hv3
    · by_cases h2 : 3 ≤ i₂.val
      · have h3 : 3 ≤ i₃.val := le_trans h2 (le_of_lt hi23)
        have hv2' : p₁[i₁.val]'(by omega) < p₁[i₀.val]'(by omega) := by
          simpa [Fin.getElem_fin, List.getElem_append_left (by omega : i₁.val < p₁.length),
            List.getElem_append_left (by omega : i₀.val < p₁.length)] using hv2
        obtain ⟨a', b', hab', ha', hb', hba'⟩ :=
          hpair ⟨i₀.val, by omega⟩ ⟨i₁.val, by omega⟩ hi01 hv2'
        refine ⟨⟨a'.val, by omega⟩, ⟨b'.val, by omega⟩, ⟨i₂.val, by omega⟩,
          ⟨i₃.val, by omega⟩, hab', by change b'.val < i₂.val; omega, hi23, ?_, ?_, ?_⟩
        · have hv1' : β[i₂.val - 3]'(by omega) < p₁[i₁.val]'(by omega) := by
            simpa [Fin.getElem_fin, List.getElem_append_left (by omega : i₁.val < p₁.length),
              List.getElem_append_right (by omega : p₁.length ≤ i₂.val), hp1] using hv1
          simpa [Fin.getElem_fin, List.getElem_append_left (by omega : b'.val < p₂.length),
            List.getElem_append_right (by omega : p₂.length ≤ i₂.val), hp2] using
            lt_of_lt_of_le hv1' hb'
        · simpa [Fin.getElem_fin, List.getElem_append_left (by omega : b'.val < p₂.length),
            List.getElem_append_left (by omega : a'.val < p₂.length)] using hba'
        · have hv3' : p₁[i₀.val]'(by omega) < β[i₃.val - 3]'(by omega) := by
            simpa [Fin.getElem_fin, List.getElem_append_left (by omega : i₀.val < p₁.length),
              List.getElem_append_right (by omega : p₁.length ≤ i₃.val), hp1] using hv3
          simpa [Fin.getElem_fin, List.getElem_append_left (by omega : a'.val < p₂.length),
            List.getElem_append_right (by omega : p₂.length ≤ i₃.val), hp2] using
            lt_of_le_of_lt ha' hv3'
      · exfalso
        exact hno3 ⟨i₀.val, by omega⟩ ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ hi01 hi12
          ⟨by simpa [Fin.getElem_fin, List.getElem_append_left (by omega : i₂.val < p₁.length),
              List.getElem_append_left (by omega : i₁.val < p₁.length)] using hv1,
           by simpa [Fin.getElem_fin, List.getElem_append_left (by omega : i₁.val < p₁.length),
              List.getElem_append_left (by omega : i₀.val < p₁.length)] using hv2⟩

/-- Helper: for `{u₀ < u₁ < u₂}`, `[u₀, u₂, u₁]` and `[u₂, u₀, u₁]` agree on `3214`. -/
private theorem pat3214_prefix3_equiv₁ {β : List (Fin 7)} {u₀ u₁ u₂ : Fin 7}
    (h01 : u₀ < u₁) (h12 : u₁ < u₂) :
    ContainsPattern pat3214 ([u₀, u₂, u₁] ++ β) ↔
      ContainsPattern pat3214 ([u₂, u₀, u₁] ++ β) := by
  have h02 : u₀ < u₂ := h01.trans h12
  constructor
  · refine pat3214_prefix3_transfer rfl rfl (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto) ?_ ?_
    · intro i j hij hlt
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
      · exact absurd hlt (not_lt_of_gt h02)
      · exact absurd hlt (not_lt_of_gt h01)
      · exact ⟨0, 2, by decide, by simp, by simp, h12⟩
    · intro i₀ i₁ i₂ h01' h12'
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
        (try exact absurd h01' (by decide)) <;> (try exact absurd h12' (by decide))
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rintro ⟨_, h⟩
      exact absurd h (not_lt_of_gt h02)
  · refine pat3214_prefix3_transfer rfl rfl (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto) ?_ ?_
    · intro i j hij hlt
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
      · exact ⟨1, 2, by decide, by simp, h01.le, h12⟩
      · exact ⟨1, 2, by decide, by simp, by simp, h12⟩
      · exact absurd hlt (not_lt_of_gt h01)
    · intro i₀ i₁ i₂ h01' h12'
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
        (try exact absurd h01' (by decide)) <;> (try exact absurd h12' (by decide))
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rintro ⟨h, _⟩
      exact absurd h (not_lt_of_gt h01)

/-- Helper: for `{u₀ < u₁ < u₂}`, `[u₁, u₀, u₂]` and `[u₁, u₂, u₀]` agree on `3214`. -/
private theorem pat3214_prefix3_equiv₂ {β : List (Fin 7)} {u₀ u₁ u₂ : Fin 7}
    (h01 : u₀ < u₁) (h12 : u₁ < u₂) :
    ContainsPattern pat3214 ([u₁, u₀, u₂] ++ β) ↔
      ContainsPattern pat3214 ([u₁, u₂, u₀] ++ β) := by
  have h02 : u₀ < u₂ := h01.trans h12
  constructor
  · refine pat3214_prefix3_transfer rfl rfl (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto) ?_ ?_
    · intro i j hij hlt
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
      · exact ⟨0, 2, by decide, by simp, by simp, h01⟩
      · exact absurd hlt (not_lt_of_gt h12)
      · exact absurd hlt (not_lt_of_gt h02)
    · intro i₀ i₁ i₂ h01' h12'
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
        (try exact absurd h01' (by decide)) <;> (try exact absurd h12' (by decide))
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rintro ⟨h, _⟩
      exact absurd h (not_lt_of_gt h02)
  · refine pat3214_prefix3_transfer rfl rfl (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto) ?_ ?_
    · intro i j hij hlt
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
      · exact absurd hlt (not_lt_of_gt h12)
      · exact ⟨0, 1, by decide, by simp, by simp, h01⟩
      · exact ⟨0, 1, by decide, h12.le, by simp, h01⟩
    · intro i₀ i₁ i₂ h01' h12'
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
        (try exact absurd h01' (by decide)) <;> (try exact absurd h12' (by decide))
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rintro ⟨_, h⟩
      exact absurd h (not_lt_of_gt h12)

/-- Enumeration of all 6 permutations of a 3-element set `{x₀, x₁, x₂}`. -/
private theorem list_perm_of_nodup_toFinset_eq_three {α : Type*} [DecidableEq α]
    {x₀ x₁ x₂ : α} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    {l : List α} (hn : l.Nodup) (hs : l.toFinset = {x₀, x₁, x₂}) :
    l = [x₀, x₁, x₂] ∨ l = [x₀, x₂, x₁] ∨ l = [x₁, x₀, x₂] ∨
      l = [x₁, x₂, x₀] ∨ l = [x₂, x₀, x₁] ∨ l = [x₂, x₁, x₀] := by
  have hlen : l.length = 3 := by
    have hc : ({x₀, x₁, x₂} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using h12
      · simp [h01, h02]
    rw [← List.toFinset_card_of_nodup hn, hs, hc]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hlen
  have ha : a = x₀ ∨ a = x₁ ∨ a = x₂ := by
    have : a ∈ ({x₀, x₁, x₂} : Finset α) := hs ▸ List.mem_toFinset.mpr (by simp)
    simpa using this
  have hb : b = x₀ ∨ b = x₁ ∨ b = x₂ := by
    have : b ∈ ({x₀, x₁, x₂} : Finset α) := hs ▸ List.mem_toFinset.mpr (by simp)
    simpa using this
  have hc' : c = x₀ ∨ c = x₁ ∨ c = x₂ := by
    have : c ∈ ({x₀, x₁, x₂} : Finset α) := hs ▸ List.mem_toFinset.mpr (by simp)
    simpa using this
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl <;> simp_all

/-- Counterexample to Observation `p:cc-hard-reverse` (`main.tex:329`) without symmetry of `Q`:
at $n = 7$ with $\pi = 4123$ and $\rho = 3214 = \pi^{\mathrm{R}}$, there exists an asymmetric
Boolean communication problem $Q : \mathrm{Fin}\ 5 \to \mathrm{Fin}\ 6 \to \mathrm{Bool}$ such
that $4123\text{-}\mathrm{PPM}_7$ is $1$-$Q$-hard while $3214\text{-}\mathrm{PPM}_7$ is not
$1$-$Q$-hard. -/
theorem exists_asymmetric_not_isKHard_reverse_ppm :
    ∃ Q : Fin 5 → Fin 6 → Bool,
      IsKHard 1 (ppmProblem pat4123 7) Q ∧
        ¬ IsKHard 1 (ppmProblem (permReverse pat4123) 7) Q := by
  refine ⟨ceQ4123, ?_, ?_⟩
  · refine isKHard_iff.mpr ⟨fun _ ↦ ceAlice4123, fun _ ↦ ceBob4123, fun a b ↦ ?_⟩
    rw [interleaveStreams_one]
    have hperm : IsPermStream 7 (ceAlice4123 a ++ ceBob4123 b) := by
      rw [isPermStream_iff_nodup_length]
      fin_cases a <;> fin_cases b <;> decide
    refine ⟨mem_ppmProblem_domain.mpr hperm, ?_⟩
    rw [mem_ppmProblem_yes]
    simp only [hperm, true_and, containsPattern_pat4123_iff, ceQ4123, ceHas4123, decide_eq_true_eq]
  · rw [permReverse_pat4123]
    intro hhard
    rcases isKHard_iff.mp hhard with ⟨f, g, hfg⟩
    have hperm : ∀ a b, IsPermStream 7 (f 0 a ++ g 0 b) := fun a b ↦ by
      have h := mem_ppmProblem_domain.mp (hfg a b).1
      rwa [interleaveStreams_one] at h
    have hiff : ∀ a b, ContainsPattern pat3214 (f 0 a ++ g 0 b) ↔ ceQ4123 a b = true :=
      fun a b ↦ by
        have h := (hfg a b).2
        rw [interleaveStreams_one, mem_ppmProblem_yes] at h
        simpa [hperm a b] using h
    let U : Finset (Fin 7) := (f 0 0).toFinset
    let V : Finset (Fin 7) := (g 0 0).toFinset
    have hU : ∀ a, (f 0 a).toFinset = U := by
      intro a
      have hp0 := hperm 0 0
      have hpa := hperm a 0
      have hd0 : Disjoint (f 0 0).toFinset (g 0 0).toFinset := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hnd := (List.nodup_append.mp (isSeqStream_iff_nodup.mp hp0.isSeqStream)).2.2
        exact hnd x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
      have hda : Disjoint (f 0 a).toFinset (g 0 0).toFinset := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hnd := (List.nodup_append.mp (isSeqStream_iff_nodup.mp hpa.isSeqStream)).2.2
        exact hnd x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
      ext x
      constructor
      · intro hx
        have hnotg : x ∉ (g 0 0).toFinset := Finset.disjoint_left.mp hda hx
        rcases List.mem_append.mp (hp0.mem x) with h1 | h2
        · exact List.mem_toFinset.mpr h1
        · exact absurd (List.mem_toFinset.mpr h2) hnotg
      · intro hx
        have hnotg : x ∉ (g 0 0).toFinset := Finset.disjoint_left.mp hd0 hx
        rcases List.mem_append.mp (hpa.mem x) with h1 | h2
        · exact List.mem_toFinset.mpr h1
        · exact absurd (List.mem_toFinset.mpr h2) hnotg
    have hV : ∀ b, (g 0 b).toFinset = V := by
      intro b
      have hp0 := hperm 0 0
      have hpb := hperm 0 b
      have hd0 : Disjoint (f 0 0).toFinset (g 0 0).toFinset := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hnd := (List.nodup_append.mp (isSeqStream_iff_nodup.mp hp0.isSeqStream)).2.2
        exact hnd x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
      have hdb : Disjoint (f 0 0).toFinset (g 0 b).toFinset := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hnd := (List.nodup_append.mp (isSeqStream_iff_nodup.mp hpb.isSeqStream)).2.2
        exact hnd x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
      ext x
      constructor
      · intro hx
        have hnotf : x ∉ (f 0 0).toFinset := Finset.disjoint_right.mp hdb hx
        rcases List.mem_append.mp (hp0.mem x) with h1 | h2
        · exact absurd (List.mem_toFinset.mpr h1) hnotf
        · exact List.mem_toFinset.mpr h2
      · intro hx
        have hnotf : x ∉ (f 0 0).toFinset := Finset.disjoint_right.mp hd0 hx
        rcases List.mem_append.mp (hpb.mem x) with h1 | h2
        · exact absurd (List.mem_toFinset.mpr h1) hnotf
        · exact List.mem_toFinset.mpr h2
    have hcard_sum : U.card + V.card = 7 := by
      have hp0 := hperm 0 0
      have hnd := List.nodup_append.mp (isSeqStream_iff_nodup.mp hp0.isSeqStream)
      have h1 : (f 0 0).length = U.card := (List.toFinset_card_of_nodup hnd.1).symm
      have h2 : (g 0 0).length = V.card := (List.toFinset_card_of_nodup hnd.2.1).symm
      have hlen := hp0.length_eq
      rw [List.length_append] at hlen
      omega
    have hf_inj : Function.Injective (f 0) := by
      intro a₁ a₂ h
      apply ceQ4123_rows_inj
      funext b
      apply Bool.eq_iff_iff.mpr
      rw [← hiff a₁ b, ← hiff a₂ b, h]
    have hg_inj : Function.Injective (g 0) := by
      intro b₁ b₂ h
      apply ceQ4123_cols_inj
      funext a
      apply Bool.eq_iff_iff.mpr
      rw [← hiff a b₁, ← hiff a b₂, h]
    have hle_fact : ∀ (S : Finset (Fin 7)) {m : ℕ} (h : Fin m → List (Fin 7)),
        Function.Injective h → (∀ i, (h i).Nodup) → (∀ i, (h i).toFinset = S) →
        m ≤ S.card.factorial := by
      intro S m h hinj hnd hto
      let e : Fin m → Equiv.Perm { x : Fin 7 // x ∈ S } := fun i ↦
        let l := h i
        have hl : l.length = S.card := by rw [← List.toFinset_card_of_nodup (hnd i), hto i]
        let f1 : Fin S.card ≃ { x : Fin 7 // x ∈ S } :=
          Equiv.ofBijective (fun k ↦ ⟨l[k.val]'(by omega), by
            have hx : l[k.val]'(by omega) ∈ (h i).toFinset :=
              List.mem_toFinset.mpr (List.getElem_mem _)
            rwa [hto i] at hx⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun k₁ k₂ hk ↦ by
              have hval : l[k₁.val]'(by omega) = l[k₂.val]'(by omega) :=
                congrArg Subtype.val hk
              have hnd_l : l.Nodup := hnd i
              have heq : (⟨k₁.val, by omega⟩ : Fin l.length) = ⟨k₂.val, by omega⟩ :=
                (List.nodup_iff_injective_getElem.mp hnd_l) hval
              exact Fin.ext (congrArg (Fin.val : Fin l.length → ℕ) heq), by simp⟩)
        ((Fintype.equivFin { x : Fin 7 // x ∈ S }).trans
          (finCongr (Fintype.card_coe S))).trans f1
      have he_inj : Function.Injective e := by
        intro i j hij
        apply hinj
        have hlen_i : (h i).length = S.card := by
          rw [← List.toFinset_card_of_nodup (hnd i), hto i]
        have hlen_j : (h j).length = S.card := by
          rw [← List.toFinset_card_of_nodup (hnd j), hto j]
        apply List.ext_getElem (hlen_i.trans hlen_j.symm)
        intro k hk1 hk2
        let x : { x : Fin 7 // x ∈ S } :=
          ((Fintype.equivFin { x : Fin 7 // x ∈ S }).trans
            (finCongr (Fintype.card_coe S))).symm ⟨k, by omega⟩
        have hx := congrArg (fun p : Equiv.Perm { x : Fin 7 // x ∈ S } ↦ (p x).val) hij
        simpa [e, x] using hx
      have hcard_le := Fintype.card_le_of_injective e he_inj
      simpa [Fintype.card_perm] using hcard_le
    have hU_ge : 5 ≤ U.card.factorial := hle_fact U (f 0) hf_inj
      (fun a ↦ (List.nodup_append.mp (isSeqStream_iff_nodup.mp (hperm a 0).isSeqStream)).1) hU
    have hV_ge : 6 ≤ V.card.factorial := hle_fact V (g 0) hg_inj
      (fun b ↦ (List.nodup_append.mp (isSeqStream_iff_nodup.mp (hperm 0 b).isSeqStream)).2.1) hV
    have hU_cases : U.card = 3 ∨ U.card = 4 := by
      have hU3 : 3 ≤ U.card := by
        by_contra hlt
        interval_cases U.card <;> simp at hU_ge
      have hV3 : 3 ≤ V.card := by
        by_contra hlt
        interval_cases V.card <;> simp at hV_ge
      omega
    rcases hU_cases with hU3 | hU4
    · let su := U.sort (· ≤ ·)
      have hsu_len : su.length = 3 := by simp [su, hU3]
      have hsu_nd : su.Nodup := U.sort_nodup (· ≤ ·)
      have hsu_sort : su.Pairwise (· ≤ ·) := U.pairwise_sort (· ≤ ·)
      have hsu_mem : ∀ x, x ∈ su ↔ x ∈ U := fun x ↦ Finset.mem_sort (· ≤ ·)
      rcases hsu_eq : su with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, t⟩⟩⟩⟩ <;>
        simp [hsu_eq] at hsu_len
      rw [hsu_eq] at hsu_nd hsu_sort hsu_mem
      have hsu_nd' := List.nodup_cons.mp hsu_nd
      have hsu_nd'' := List.nodup_cons.mp hsu_nd'.2
      have hsu_sort' := List.pairwise_cons.mp hsu_sort
      have hsu_sort'' := List.pairwise_cons.mp hsu_sort'.2
      have hu01 : u₀ < u₁ :=
        lt_of_le_of_ne (hsu_sort'.1 u₁ (by simp)) (fun h ↦ hsu_nd'.1 (by simp [h]))
      have hu12 : u₁ < u₂ :=
        lt_of_le_of_ne (hsu_sort''.1 u₂ (by simp)) (fun h ↦ hsu_nd''.1 (by simp [h]))
      have hU_eq : U = {u₀, u₁, u₂} := by
        ext x; rw [← hsu_mem x]; simp
      let cls : List (Fin 7) → Fin 4 := fun l ↦
        if l = [u₀, u₁, u₂] then 0
        else if l = [u₀, u₂, u₁] ∨ l = [u₂, u₀, u₁] then 1
        else if l = [u₁, u₀, u₂] ∨ l = [u₁, u₂, u₀] then 2
        else 3
      obtain ⟨a₁, a₂, hne, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun a : Fin 5 ↦ cls (f 0 a)) (by decide)
      have hrow : ∀ b : Fin 6, ceQ4123 a₁ b = ceQ4123 a₂ b := by
        intro b
        apply Bool.eq_iff_iff.mpr
        rw [← hiff a₁ b, ← hiff a₂ b]
        have h1 := list_perm_of_nodup_toFinset_eq_three hu01.ne (hu01.trans hu12).ne hu12.ne
          (List.nodup_append.mp (isSeqStream_iff_nodup.mp (hperm a₁ 0).isSeqStream)).1
          ((hU a₁).trans hU_eq)
        have h2 := list_perm_of_nodup_toFinset_eq_three hu01.ne (hu01.trans hu12).ne hu12.ne
          (List.nodup_append.mp (isSeqStream_iff_nodup.mp (hperm a₂ 0).isSeqStream)).1
          ((hU a₂).trans hU_eq)
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
          rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
          rw [h1, h2] at heq ⊢
        all_goals first
          | exact pat3214_prefix3_equiv₁ hu01 hu12
          | exact (pat3214_prefix3_equiv₁ hu01 hu12).symm
          | exact pat3214_prefix3_equiv₂ hu01 hu12
          | exact (pat3214_prefix3_equiv₂ hu01 hu12).symm
          | (exfalso; simp [cls, hu01.ne, hu01.ne.symm, hu12.ne, hu12.ne.symm,
              (hu01.trans hu12).ne, (hu01.trans hu12).ne.symm] at heq)
      exact hne (ceQ4123_rows_inj (funext hrow))
    · have hV3 : V.card = 3 := by omega
      let sv := V.sort (· ≤ ·)
      have hsv_len : sv.length = 3 := by simp [sv, hV3]
      have hsv_nd : sv.Nodup := V.sort_nodup (· ≤ ·)
      have hsv_sort : sv.Pairwise (· ≤ ·) := V.pairwise_sort (· ≤ ·)
      have hsv_mem : ∀ x, x ∈ sv ↔ x ∈ V := fun x ↦ Finset.mem_sort (· ≤ ·)
      rcases hsv_eq : sv with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, t⟩⟩⟩⟩ <;>
        simp [hsv_eq] at hsv_len
      rw [hsv_eq] at hsv_nd hsv_sort hsv_mem
      have hsv_nd' := List.nodup_cons.mp hsv_nd
      have hsv_nd'' := List.nodup_cons.mp hsv_nd'.2
      have hsv_sort' := List.pairwise_cons.mp hsv_sort
      have hsv_sort'' := List.pairwise_cons.mp hsv_sort'.2
      have hv01 : v₀ < v₁ :=
        lt_of_le_of_ne (hsv_sort'.1 v₁ (by simp)) (fun h ↦ hsv_nd'.1 (by simp [h]))
      have hv12 : v₁ < v₂ :=
        lt_of_le_of_ne (hsv_sort''.1 v₂ (by simp)) (fun h ↦ hsv_nd''.1 (by simp [h]))
      have hV_eq : V = {v₀, v₁, v₂} := by
        ext x; rw [← hsv_mem x]; simp
      let cls : List (Fin 7) → Fin 5 := fun l ↦
        if l = [v₀, v₁, v₂] ∨ l = [v₀, v₂, v₁] then 0
        else if l = [v₁, v₀, v₂] then 1
        else if l = [v₁, v₂, v₀] then 2
        else if l = [v₂, v₀, v₁] then 3
        else 4
      obtain ⟨b₁, b₂, hne, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun b : Fin 6 ↦ cls (g 0 b)) (by decide)
      have hcol : ∀ a : Fin 5, ceQ4123 a b₁ = ceQ4123 a b₂ := by
        intro a
        apply Bool.eq_iff_iff.mpr
        rw [← hiff a b₁, ← hiff a b₂]
        have h1 := list_perm_of_nodup_toFinset_eq_three hv01.ne (hv01.trans hv12).ne hv12.ne
          (List.nodup_append.mp (isSeqStream_iff_nodup.mp (hperm 0 b₁).isSeqStream)).2.1
          ((hV b₁).trans hV_eq)
        have h2 := list_perm_of_nodup_toFinset_eq_three hv01.ne (hv01.trans hv12).ne hv12.ne
          (List.nodup_append.mp (isSeqStream_iff_nodup.mp (hperm 0 b₂).isSeqStream)).2.1
          ((hV b₂).trans hV_eq)
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
          rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
          rw [h1, h2] at heq ⊢
        all_goals first
          | exact pat3214_suffix3_equiv hv01 hv12
          | exact (pat3214_suffix3_equiv hv01 hv12).symm
          | (exfalso; simp [cls, hv01.ne, hv01.ne.symm, hv12.ne, hv12.ne.symm,
              (hv01.trans hv12).ne, (hv01.trans hv12).ne.symm] at heq)
      exact hne (ceQ4123_cols_inj (funext hcol))

end Papers.arxiv_2507_11291
