/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import StellarExecution.FusionLoops

/-!
# Stranded rays: a condition both needed and enough

*Before and Together: Execution Order in Stellar Resolution*, section 4, "A condition both needed
and enough".

`FusionLoops.cut_expand` cuts a correct saturated diagram into its pieces and its second-stage
diagram under two conditions, no lost partner and no vanished partner. Both speak of every
first-stage diagram. This file replaces them by a condition on the second-stage diagram itself.

**Stranded** (`Stranded`): a free ray occurrence whose position has a possible partner in the
whole constellation. The second-stage diagram is read on the diagram, as `Stage2` is, so its free
rays are those of the whole diagram: a stranded ray is a free ray of the second stage whose
original ray has a partner all at once. A lost or a vanished partner is how a ray gets stranded.

**One assumption** (`NoSplit`): no ray of the first stage has possible partners on both sides, one
that the first stage can link and one that it cannot. Staged by colours, where two rays can be
linked only when their colours make a pair, it holds by itself (`noSplit_colours`). No vanished
partner implies it (`noSplit_of_condB`, by `condB_no_split`).

**Results.**
* `cut_stranded`: with that assumption and no other, a diagram is correct and saturated exactly when
  its pieces are correct saturated diagrams of the first stage, the diagram they form with the rest
  is a correct saturated diagram of the second stage, and it leaves no ray stranded. With the
  correspondence of `PieceSymmetry` and `StagedCut`, which do not use the conditions, the run in
  stages gives the joint results plus one for each correct saturated second-stage diagram with a
  stranded ray; the two agree, counted up to the symmetries of the pieces, exactly when there is
  none.
* `cut_stranded_colours`: the same, staged by colours.
* `not_stranded_of_conditions`: no lost and no vanished partner leave no ray of a correct saturated
  second-stage diagram stranded, so `cut_expand` is a case of `cut_stranded`.
* `cut_split`: with no assumption at all, for any staging. A *split link* (`SplitLink`) joins a
  ray of the first stage that has a possible partner there to a ray the first stage cannot link; a
  piece of a correct saturated diagram is saturated in the first stage exactly when no such link
  leaves it. A diagram is correct and saturated with no split link exactly when its pieces and its
  second-stage diagram are correct and saturated and it leaves no ray stranded. So the run in
  stages lacks the correct saturated diagrams with a split link and adds those with a stranded
  ray; `not_splitLink` gives `cut_stranded` back under `NoSplit`.

Checked by computer, staged by colours, diagrams up to six stars once expanded: in all 97 runs on
random constellations with a lost or a vanished partner, dropping the second-stage diagrams with a
stranded ray gives the joint results.
-/

namespace FusionLoops

open FusionVariables Classical

variable {U : UnifV}

/-- No ray of the first stage has possible partners on both sides: if it has one that the first
stage can link, every possible partner of it is one the first stage can link. -/
def NoSplit (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) : Prop :=
  ∀ s t u, Partner C s t → first s.1 = true → first t.1 = true → col s = true →
    col t = true → Partner C s u → first u.1 = true ∧ col u = true

/-- Staged by colours, with partners of a first-stage colour of a first-stage colour too, no ray
has partners on both sides. -/
theorem noSplit_colours {C : MConstellation U} {col : Slot → Bool}
    (hcol : ∀ s t, Partner C s t → col s = true → col t = true) :
    NoSplit C (fun _ => true) col :=
  fun s _ u _ _ _ cs _ hsu => ⟨rfl, hcol s u hsu cs⟩

/-- No vanished partner implies it. -/
theorem noSplit_of_condB {C : MConstellation U} {first : Nat → Bool} {col : Slot → Bool}
    (hb : CondB C first col) : NoSplit C first col := by
  intro s t u hst fs ft cs ct hsu
  exact Classical.byContradiction fun h => condB_no_split hb hst fs ft cs ct hsu h

/-- A stranded ray occurrence: free, though its position has a possible partner. -/
def Stranded (C : MConstellation U) (d : Diagram U) (r : ROcc) : Prop :=
  d.live C r ∧ d.link r = none ∧ ∃ t, Partner C (d.slot r) t

section stranded

variable {C : MConstellation U} {first : Nat → Bool} {col : Slot → Bool} {d : Diagram U}
  {pc : Nat → Nat}

/-- A diagram is saturated exactly when it leaves no ray stranded. -/
theorem saturated_iff_not_stranded : d.Saturated C ↔ ∀ r, ¬ Stranded C d r :=
  ⟨fun h r ⟨hr, hn, ht⟩ => h r hr ht hn, fun h r hr ht hn => h r ⟨hr, hn, ht⟩⟩

/-- **Cutting a diagram into stages, with stranded rays.** When no ray of the first stage has
possible partners on both sides, and with no other condition, a diagram of the whole constellation
is correct and saturated exactly when its pieces are correct saturated diagrams of the first stage,
the diagram they form with the rest is a correct saturated diagram of the second stage, and it
leaves no ray stranded. -/
theorem cut_stranded (hns : NoSplit C first col) (hwf : d.WF C) (hpc : Pieces first col d pc) :
    d.CorrectSat C ↔
      (∀ v ∈ d.occ, first (d.lab v) = true →
        (piece first col d pc (pc v)).CorrectSat (firstPart C first col)) ∧
      ∃ σs : Nat → U.Subst, (∀ v ∈ d.occ, first (d.lab v) = true →
          U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) = some (σs (pc v))) ∧
        Stage2 C first col d pc σs ∧ ∀ r, ¬ Stranded C d r := by
  constructor
  · rintro ⟨-, hcon, hsat, σ, hσ⟩
    have hU : Unifies U.toUnif σ (d.eqsAll C) := (mgu_isMGU hσ).1
    have hUp : ∀ c, Unifies U.toUnif σ ((piece first col d pc c).eqsAll (firstPart C first col)) :=
      fun c => unifies_piece.2 (fun r r' hl _ _ hlk _ =>
        (unifies_linkEqs.1 hU) r (mem_rays.2 hl) r' hlk trivial)
    have pcs : ∀ v ∈ d.occ, first (d.lab v) = true →
        (piece first col d pc (pc v)).CorrectSat (firstPart C first col) := by
      intro v hv fv
      refine ⟨piece_wf hwf hpc _, piece_connected hpc hv fv, ?_, mgu_of_unifies (hUp _)⟩
      rintro r hr ⟨t, ht⟩ hnone
      obtain ⟨hl, f1, hc⟩ := piece_live.1 hr
      obtain ⟨hpt, fs, ft, c1, ct⟩ := partner_firstPart.1 ht
      cases hlk : d.link r with
      | none => exact hsat r hl ⟨t, hpt⟩ hlk
      | some r' =>
        have hin := hns _ _ _ hpt fs ft c1 ct (hwf.conn r r' hlk)
        have := piece_link.2 ⟨f1, hc, hlk, ⟨f1, hin.1, c1, hin.2⟩⟩
        rw [hnone] at this
        cases this
    let σs : Nat → U.Subst := fun c =>
      (U.mgu ((piece first col d pc c).eqsAll (firstPart C first col))).getD σ
    have hσs : ∀ v ∈ d.occ, first (d.lab v) = true →
        U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) =
          some (σs (pc v)) := by
      intro v hv fv
      obtain ⟨σ', h'⟩ := (pcs v hv fv).2.2.2
      simp [σs, h']
    refine ⟨pcs, σs, hσs, ⟨?_, ?_, ?_, ?_⟩, saturated_iff_not_stranded.1 hsat⟩
    · -- connected
      exact ⟨hcon.1, fun v hv w hw => path_to_qpath hwf hpc (hcon.2 v hv w hw)⟩
    · -- the links of the second stage are possible connections there
      have inst : ∀ r, d.live C r → ∃ ρ : U.Subst,
          U.app σ (d.ot C r) = U.app ρ (qt C first d pc σs r) := by
        intro r hr
        unfold qt
        split
        next fr =>
          obtain ⟨ρ, hρ⟩ := (mgu_isMGU (hσs r.1 hr.1 fr)).2 σ (hUp _)
          exact ⟨ρ, hρ _⟩
        next => exact ⟨σ, rfl⟩
      intro r r' hl _
      obtain ⟨l1, l2⟩ := hwf.live r r' hl
      obtain ⟨ρ₁, h₁⟩ := inst r l1
      obtain ⟨ρ₂, h₂⟩ := inst r' l2
      exact ⟨ρ₁, ρ₂, by
        rw [← h₁, ← h₂]
        exact (unifies_linkEqs.1 hU) r (mem_rays.2 l1) r' hl trivial⟩
    · -- saturated in the second stage
      intro r hr hnone hpsi
      rcases hpsi with ⟨t, ht, -, hsg, hci⟩ | ⟨P, σ', r', -, -, hr', -, hsg, hci⟩
      · exact hsat r hr ⟨t, partner_of_ci hr ht hsg (ci_qt_left hci)⟩ hnone
      · have hs' : P.slot r' ∈ C.slots := (mem_firstPart.1 hr'.2).1
        have h1 := ci_right hci
        unfold Diagram.ot at h1
        exact hsat r hr ⟨P.slot r', partner_of_ci hr hs' hsg (ci_qt_left (ci_right h1))⟩ hnone
    · -- correct in the second stage
      obtain ⟨σ₁, hm, hq⟩ := first_stage hwf hpc hσs σ
      obtain ⟨σ₂, h₂⟩ := exists_mgu_appE' hm (unifies_split.1 hU)
      exact mgu_of_unifies ((unifies_Q hwf hq).1 (mgu_isMGU h₂).1)
  · rintro ⟨-, σs, hσs, ⟨⟨hqn, hqc⟩, -, -, σ₂, hσ₂⟩, hstr⟩
    refine ⟨hwf, ⟨hqn, fun v hv w hw => (qpath_to_path hwf hpc (hqc v hv w hw) hv).2⟩,
      saturated_iff_not_stranded.2 hstr, ?_⟩
    obtain ⟨σ₁, hm, hq⟩ := first_stage hwf hpc hσs σ₂
    have h₂ : IsMGU U.toUnif σ₂ (appE U.toUnif σ₁ (eqsCross C first col d)) :=
      isMGU_congr (fun τ => (unifies_Q hwf hq).symm) (mgu_isMGU hσ₂)
    exact mgu_of_unifies (unifies_split.2 (isMGU_comp hm h₂).1)

/-- **Staged by colours.** Every star in the first stage, and partners of a first-stage colour of
a first-stage colour too: with no other condition, a diagram is correct and saturated exactly when
its pieces and its second-stage diagram are, and it leaves no ray stranded. -/
theorem cut_stranded_colours {d : Diagram U} {col : Slot → Bool}
    (hcol : ∀ s t, Partner C s t → col s = true → col t = true) (hwf : d.WF C)
    (hpc : Pieces (fun _ => true) col d pc) :
    d.CorrectSat C ↔
      (∀ v ∈ d.occ, (fun _ => true) (d.lab v) = true →
        (piece (fun _ => true) col d pc (pc v)).CorrectSat (firstPart C (fun _ => true) col)) ∧
      ∃ σs : Nat → U.Subst, (∀ v ∈ d.occ, (fun _ => true) (d.lab v) = true →
          U.mgu ((piece (fun _ => true) col d pc (pc v)).eqsAll
            (firstPart C (fun _ => true) col)) = some (σs (pc v))) ∧
        Stage2 C (fun _ => true) col d pc σs ∧ ∀ r, ¬ Stranded C d r :=
  cut_stranded (noSplit_colours hcol) hwf hpc

/-- No lost and no vanished partner leave no ray of a correct saturated second-stage diagram
stranded: so `cut_expand` is a case of `cut_stranded`. -/
theorem not_stranded_of_conditions {σs : Nat → U.Subst} (ha : CondA C first col)
    (hb : CondB C first col) (hwf : d.WF C) (hpc : Pieces first col d pc)
    (hpcs : ∀ v ∈ d.occ, first (d.lab v) = true →
      (piece first col d pc (pc v)).CorrectSat (firstPart C first col))
    (hσs : ∀ v ∈ d.occ, first (d.lab v) = true →
      U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) = some (σs (pc v)))
    (h2 : Stage2 C first col d pc σs) : ∀ r, ¬ Stranded C d r :=
  saturated_iff_not_stranded.1 ((cut_expand ha hb hwf hpc).2 ⟨hpcs, σs, hσs, h2⟩).2.2.1

/-- A split link: from a ray of the first stage that has a possible partner there, to a ray the
first stage cannot link. -/
def SplitLink (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) (d : Diagram U)
    (r r' : ROcc) : Prop :=
  d.link r = some r' ∧ ¬ FL first col d r r' ∧ first (d.lab r.1) = true ∧ col (d.slot r) = true ∧
    ∃ t, Partner C (d.slot r) t ∧ first t.1 = true ∧ col t = true

/-- With no ray of the first stage having partners on both sides, no diagram has a split link. -/
theorem not_splitLink (hns : NoSplit C first col) (hwf : d.WF C) (r r' : ROcc) :
    ¬ SplitLink C first col d r r' := by
  rintro ⟨hlk, hfl, f1, c1, t, hpt, ft, ct⟩
  have hin := hns _ _ _ hpt f1 ft c1 ct (hwf.conn r r' hlk)
  exact hfl ⟨f1, hin.1, c1, hin.2⟩

/-- **Cutting a diagram into stages, any staging.** With no assumption at all, a diagram of the
whole constellation is correct and saturated and has no split link exactly when its pieces are
correct saturated diagrams of the first stage, the diagram they form with the rest is a correct
saturated diagram of the second stage, and it leaves no ray stranded. So the run in stages lacks the
correct saturated diagrams with a split link and adds those with a stranded ray. -/
theorem cut_split (hwf : d.WF C) (hpc : Pieces first col d pc) :
    (d.CorrectSat C ∧ ∀ r r', ¬ SplitLink C first col d r r') ↔
      (∀ v ∈ d.occ, first (d.lab v) = true →
        (piece first col d pc (pc v)).CorrectSat (firstPart C first col)) ∧
      ∃ σs : Nat → U.Subst, (∀ v ∈ d.occ, first (d.lab v) = true →
          U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) = some (σs (pc v))) ∧
        Stage2 C first col d pc σs ∧ ∀ r, ¬ Stranded C d r := by
  constructor
  · rintro ⟨⟨-, hcon, hsat, σ, hσ⟩, hspl⟩
    have hU : Unifies U.toUnif σ (d.eqsAll C) := (mgu_isMGU hσ).1
    have hUp : ∀ c, Unifies U.toUnif σ ((piece first col d pc c).eqsAll (firstPart C first col)) :=
      fun c => unifies_piece.2 (fun r r' hl _ _ hlk _ =>
        (unifies_linkEqs.1 hU) r (mem_rays.2 hl) r' hlk trivial)
    have pcs : ∀ v ∈ d.occ, first (d.lab v) = true →
        (piece first col d pc (pc v)).CorrectSat (firstPart C first col) := by
      intro v hv fv
      refine ⟨piece_wf hwf hpc _, piece_connected hpc hv fv, ?_, mgu_of_unifies (hUp _)⟩
      rintro r hr ⟨t, ht⟩ hnone
      obtain ⟨hl, f1, hc⟩ := piece_live.1 hr
      obtain ⟨hpt, fs, ft, c1, ct⟩ := partner_firstPart.1 ht
      cases hlk : d.link r with
      | none => exact hsat r hl ⟨t, hpt⟩ hlk
      | some r' =>
        by_cases hfl : FL first col d r r'
        · have := piece_link.2 ⟨f1, hc, hlk, hfl⟩
          rw [hnone] at this
          cases this
        · exact hspl r r' ⟨hlk, hfl, f1, c1, t, hpt, ft, ct⟩
    let σs : Nat → U.Subst := fun c =>
      (U.mgu ((piece first col d pc c).eqsAll (firstPart C first col))).getD σ
    have hσs : ∀ v ∈ d.occ, first (d.lab v) = true →
        U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) =
          some (σs (pc v)) := by
      intro v hv fv
      obtain ⟨σ', h'⟩ := (pcs v hv fv).2.2.2
      simp [σs, h']
    refine ⟨pcs, σs, hσs, ⟨?_, ?_, ?_, ?_⟩, saturated_iff_not_stranded.1 hsat⟩
    · exact ⟨hcon.1, fun v hv w hw => path_to_qpath hwf hpc (hcon.2 v hv w hw)⟩
    · have inst : ∀ r, d.live C r → ∃ ρ : U.Subst,
          U.app σ (d.ot C r) = U.app ρ (qt C first d pc σs r) := by
        intro r hr
        unfold qt
        split
        next fr =>
          obtain ⟨ρ, hρ⟩ := (mgu_isMGU (hσs r.1 hr.1 fr)).2 σ (hUp _)
          exact ⟨ρ, hρ _⟩
        next => exact ⟨σ, rfl⟩
      intro r r' hl _
      obtain ⟨l1, l2⟩ := hwf.live r r' hl
      obtain ⟨ρ₁, h₁⟩ := inst r l1
      obtain ⟨ρ₂, h₂⟩ := inst r' l2
      exact ⟨ρ₁, ρ₂, by
        rw [← h₁, ← h₂]
        exact (unifies_linkEqs.1 hU) r (mem_rays.2 l1) r' hl trivial⟩
    · intro r hr hnone hpsi
      rcases hpsi with ⟨t, ht, -, hsg, hci⟩ | ⟨P, σ', r', -, -, hr', -, hsg, hci⟩
      · exact hsat r hr ⟨t, partner_of_ci hr ht hsg (ci_qt_left hci)⟩ hnone
      · have hs' : P.slot r' ∈ C.slots := (mem_firstPart.1 hr'.2).1
        have h1 := ci_right hci
        unfold Diagram.ot at h1
        exact hsat r hr ⟨P.slot r', partner_of_ci hr hs' hsg (ci_qt_left (ci_right h1))⟩ hnone
    · obtain ⟨σ₁, hm, hq⟩ := first_stage hwf hpc hσs σ
      obtain ⟨σ₂, h₂⟩ := exists_mgu_appE' hm (unifies_split.1 hU)
      exact mgu_of_unifies ((unifies_Q hwf hq).1 (mgu_isMGU h₂).1)
  · rintro ⟨pcs, σs, hσs, ⟨⟨hqn, hqc⟩, -, -, σ₂, hσ₂⟩, hstr⟩
    refine ⟨⟨hwf, ⟨hqn, fun v hv w hw => (qpath_to_path hwf hpc (hqc v hv w hw) hv).2⟩,
      saturated_iff_not_stranded.2 hstr, ?_⟩, ?_⟩
    · obtain ⟨σ₁, hm, hq⟩ := first_stage hwf hpc hσs σ₂
      have h₂ : IsMGU U.toUnif σ₂ (appE U.toUnif σ₁ (eqsCross C first col d)) :=
        isMGU_congr (fun τ => (unifies_Q hwf hq).symm) (mgu_isMGU hσ₂)
      exact mgu_of_unifies (unifies_split.2 (isMGU_comp hm h₂).1)
    · rintro r r' ⟨hlk, hfl, f1, c1, t, hpt, ft, ct⟩
      have hr : d.live C r := (hwf.live r r' hlk).1
      have hlive : (piece first col d pc (pc r.1)).live (firstPart C first col) r :=
        piece_live.2 ⟨hr, f1, rfl⟩
      have hnone : (piece first col d pc (pc r.1)).link r = none := by
        cases h : (piece first col d pc (pc r.1)).link r with
        | none => rfl
        | some r'' =>
          obtain ⟨-, -, hlk', hfl'⟩ := piece_link.1 h
          rw [hlk] at hlk'
          cases hlk'
          exact absurd hfl' hfl
      exact (pcs r.1 hr.1 f1).2.2.1 r hlive
        ⟨t, partner_firstPart.2 ⟨hpt, f1, ft, c1, ct⟩⟩ hnone

end stranded

end FusionLoops
