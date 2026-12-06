import Mathlib.Tactic.IntervalCases
import Certs.N01994
import Certs.N01995
import Certs.N01996
import Certs.N01997
import Certs.N01998
import Certs.N01999
import Certs.N02000
import Certs.N02001
import Certs.N02002
import Certs.N02003
import Certs.N02004
import Certs.N02005
import Certs.N02006
import Certs.N02007
import Certs.N02008
import Certs.N02009
import Certs.N02010
import Certs.N02011
import Certs.N02012
import Certs.N02013
import Certs.N02014
import Certs.N02015
import Certs.N02016
import Certs.N02017
import Certs.N02018

/-! The range `[1994, 2018]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1994_2018 :
    ∀ n, 1994 ≤ n → n ≤ 2018 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1994
  · exact certified_n_1995
  · exact certified_n_1996
  · exact certified_n_1997
  · exact certified_n_1998
  · exact certified_n_1999
  · exact certified_n_2000
  · exact certified_n_2001
  · exact certified_n_2002
  · exact certified_n_2003
  · exact certified_n_2004
  · exact certified_n_2005
  · exact certified_n_2006
  · exact certified_n_2007
  · exact certified_n_2008
  · exact certified_n_2009
  · exact certified_n_2010
  · exact certified_n_2011
  · exact certified_n_2012
  · exact certified_n_2013
  · exact certified_n_2014
  · exact certified_n_2015
  · exact certified_n_2016
  · exact certified_n_2017
  · exact certified_n_2018

end PowerProducts
