import Mathlib.Tactic.IntervalCases
import Certs.N04125
import Certs.N04126
import Certs.N04127
import Certs.N04128
import Certs.N04129
import Certs.N04130
import Certs.N04131
import Certs.N04132
import Certs.N04133
import Certs.N04134
import Certs.N04135
import Certs.N04136
import Certs.N04137
import Certs.N04138
import Certs.N04139
import Certs.N04140
import Certs.N04141
import Certs.N04142
import Certs.N04143
import Certs.N04144
import Certs.N04145
import Certs.N04146
import Certs.N04147
import Certs.N04148
import Certs.N04149

/-! The range `[4125, 4149]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4125_4149 :
    ∀ n, 4125 ≤ n → n ≤ 4149 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4125
  · exact certified_n_4126
  · exact certified_n_4127
  · exact certified_n_4128
  · exact certified_n_4129
  · exact certified_n_4130
  · exact certified_n_4131
  · exact certified_n_4132
  · exact certified_n_4133
  · exact certified_n_4134
  · exact certified_n_4135
  · exact certified_n_4136
  · exact certified_n_4137
  · exact certified_n_4138
  · exact certified_n_4139
  · exact certified_n_4140
  · exact certified_n_4141
  · exact certified_n_4142
  · exact certified_n_4143
  · exact certified_n_4144
  · exact certified_n_4145
  · exact certified_n_4146
  · exact certified_n_4147
  · exact certified_n_4148
  · exact certified_n_4149

end PowerProducts
