import Lean

namespace SharedBudget

structure State where
  bio : Nat
  plasma : Nat
  reserve : Nat

def total (s : State) : Nat :=
  s.bio + s.plasma + s.reserve

def Step (s t : State) : Prop :=
  total t ≤ total s

inductive Runs : State → State → Prop where
  | zero (s : State) : Runs s s
  | next {s t u : State} : Step s t → Runs t u → Runs s u

def Hoare (pre post : State → Prop) : Prop :=
  ∀ s t, pre s → Runs s t → post t

theorem shared_budget (C : Nat) :
    Hoare (fun s => total s ≤ C)
      (fun t => t.bio + t.plasma ≤ C) := by
  intro s t hpre hrun
  have htotal : total t ≤ total s := by
    induction hrun with
    | zero s => exact Nat.le_refl (total s)
    | next hstep _ ih =>
      exact Nat.le_trans (ih (Nat.le_trans hstep hpre)) hstep
  simp only [total] at htotal hpre
  omega

end SharedBudget