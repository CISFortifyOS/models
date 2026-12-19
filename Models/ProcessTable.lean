module

public import Models.Process
public import Mathlib.Data.Finmap

public abbrev ProcessTable := Finmap (fun _ : ProcessId => Process)

namespace ProcessTable

@[expose] public def emptyTable : ProcessTable := ∅

@[expose] public def addProcess (tbl : ProcessTable) (p : Process) : ProcessTable :=
  tbl.insert p.pid p

@[expose] public def getProcess (tbl : ProcessTable) (pid : ProcessId) : Option Process :=
  tbl.lookup pid

@[expose] public def Has (pt : ProcessTable) (p : Process) : Prop :=
  pt.getProcess p.pid = some p

@[simp] public theorem emptyTable_eq : emptyTable = (∅ : ProcessTable) := rfl

@[simp] public theorem addProcess_eq (tbl : ProcessTable) (p : Process) :
    tbl.addProcess p = tbl.insert p.pid p := rfl

@[simp] public theorem getProcess_eq (tbl : ProcessTable) (pid : ProcessId) :
    tbl.getProcess pid = tbl.lookup pid := rfl

/-! ### `getProcess` -/

@[simp] public theorem getProcess_emptyTable (pid : ProcessId) :
    emptyTable.getProcess pid = none := by
  simp [getProcess, emptyTable]

@[simp] public theorem getProcess_addProcess_self (tbl : ProcessTable) (p : Process) :
    (tbl.addProcess p).getProcess p.pid = some p := by
  simp [getProcess, addProcess]

public theorem getProcess_addProcess_of_ne (tbl : ProcessTable) (p : Process) {pid : ProcessId}
    (h : pid ≠ p.pid) :
    (tbl.addProcess p).getProcess pid = tbl.getProcess pid := by
  simp only [getProcess, addProcess]
  exact Finmap.lookup_insert_of_ne _ h

public theorem getProcess_addProcess (tbl : ProcessTable) (p : Process) (pid : ProcessId) :
    (tbl.addProcess p).getProcess pid = if pid = p.pid then some p else tbl.getProcess pid := by
  by_cases h : pid = p.pid
  · subst h; simp
  · simp [h]

public theorem getProcess_addProcess_eq_some {tbl : ProcessTable} {p q : Process}
    {pid : ProcessId} :
    (tbl.addProcess p).getProcess pid = some q ↔
      (pid = p.pid ∧ q = p) ∨ (pid ≠ p.pid ∧ tbl.getProcess pid = some q) := by
  by_cases h : pid = p.pid
  · subst h
    simp [eq_comm]
  · simp [h]

/-- A lookup in a singleton table can only return the inserted process. -/
public theorem eq_of_getProcess_addProcess_emptyTable {p q : Process} {pid : ProcessId}
    (h : (emptyTable.addProcess p).getProcess pid = some q) : q = p := by
  rcases getProcess_addProcess_eq_some.mp h with ⟨_, hq⟩ | ⟨_, h'⟩
  · exact hq
  · simp at h'

public theorem pid_eq_of_getProcess_addProcess_emptyTable {p q : Process} {pid : ProcessId}
    (h : (emptyTable.addProcess p).getProcess pid = some q) : pid = p.pid := by
  rcases getProcess_addProcess_eq_some.mp h with ⟨hp, _⟩ | ⟨_, h'⟩
  · exact hp
  · simp at h'

/-! ### Membership -/

public theorem getProcess_isSome_iff (tbl : ProcessTable) (pid : ProcessId) :
    (tbl.getProcess pid).isSome ↔ pid ∈ tbl := by
  simp [getProcess, Finmap.lookup_isSome]

public theorem getProcess_eq_none_iff (tbl : ProcessTable) (pid : ProcessId) :
    tbl.getProcess pid = none ↔ pid ∉ tbl := by
  simp [getProcess, Finmap.lookup_eq_none]

@[simp] public theorem not_mem_emptyTable (pid : ProcessId) : pid ∉ emptyTable := by
  intro contra
  contradiction

@[simp] public theorem mem_addProcess {tbl : ProcessTable} {p : Process} {pid : ProcessId} :
    pid ∈ tbl.addProcess p ↔ pid = p.pid ∨ pid ∈ tbl := by
  simp [addProcess, Finmap.mem_insert]

public theorem mem_addProcess_emptyTable {p : Process} {pid : ProcessId} :
    pid ∈ emptyTable.addProcess p ↔ pid = p.pid := by
  simp
  intro h
  contradiction

@[simp] public theorem mem_keys_addProcess {tbl : ProcessTable} {p : Process} {pid : ProcessId} :
    pid ∈ (tbl.addProcess p).keys ↔ pid = p.pid ∨ pid ∈ tbl.keys := by
  constructor
  · intro h
    rw [ProcessTable.addProcess] at h
    apply Finmap.mem_keys.mp at h
    apply Finmap.mem_insert.mp at h
    cases h with
    | inl h => left; assumption
    | inr h => right; apply Finmap.mem_keys.mpr; assumption
  · intro h
    rw [ProcessTable.addProcess]
    apply Finmap.mem_keys.mpr
    apply Finmap.mem_insert.mpr
    rwa [propext Finmap.mem_keys] at h

@[simp] public theorem not_mem_keys_emptyTable (pid : ProcessId) :
    pid ∉ emptyTable.keys := by
  simp [emptyTable]

end ProcessTable
