// Route B: exhaustive direct trial division.  It intentionally shares no sieve,
// prime table, filter, or helper with Route A.
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int kLowerCutoff = 42743;
constexpr int kPrimalityCutoff = kLowerCutoff + 8;

bool is_prime_by_all_divisors(int n) {
  if (n < 2) return false;
  for (int divisor = 2; divisor <= n / divisor; ++divisor) {
    if (n % divisor == 0) return false;
  }
  return true;
}

std::vector<int> enumerate_gap8_pairs() {
  std::vector<int> result;
  for (int p = 0; p <= kLowerCutoff; ++p) {
    if (is_prime_by_all_divisors(p) && is_prime_by_all_divisors(p + 8)) {
      result.push_back(p);
    }
  }
  return result;
}

int self_test() {
  if (is_prime_by_all_divisors(1) || !is_prime_by_all_divisors(2) ||
      !is_prime_by_all_divisors(47) || is_prime_by_all_divisors(49) ||
      !is_prime_by_all_divisors(42751)) {
    return 1;
  }
  return 0;
}

int main(int argc, char** argv) {
  if (argc == 2 && std::string(argv[1]) == "--self-test") return self_test();
  if (argc != 3 || std::string(argv[1]) != "--output") {
    std::cerr << "usage: route_b --output PATH | --self-test\n";
    return 2;
  }
  const std::vector<int> pairs = enumerate_gap8_pairs();
  std::ofstream output(argv[2]);
  if (!output) throw std::runtime_error("cannot open output CSV");
  output << "event_index,lower_member\n";
  for (std::size_t i = 0; i < pairs.size(); ++i) output << (i + 1) << ',' << pairs[i] << '\n';
  const bool candidate_upper_prime = !pairs.empty() && pairs.back() == kLowerCutoff &&
      is_prime_by_all_divisors(kPrimalityCutoff);
  std::cout << "route=B events=" << pairs.size()
            << " candidate_upper_prime=" << (candidate_upper_prime ? "true" : "false") << '\n';
  return candidate_upper_prime ? 0 : 1;
}
